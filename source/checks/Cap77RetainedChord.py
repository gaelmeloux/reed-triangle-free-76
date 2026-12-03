"""Independent histogram proof for 39 binomial trials with the original miss mean."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
import json

ROWS = 76
D = 512
FIX = 1 << 54
BINS = 1 << 26
SCALE = 10**12
MARK = [0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358] + [0]*33
REWARD = [1866116] + MARK[1:8]
NORMAL = Q(61, 41)**ROWS


def w(s):
    return Q(MARK[s], 10**6*s)


def supports():
    lines = [(Q(0), Q(0))]
    for s in (5, 6, 7):
        m = (w(s) - w(s+1)) / (Q(1,s)-Q(1,s+1))
        lines.append((m, w(s)-m/s))
    for s in range(5, 41):
        lam = (Q(1,s)-Q(1,40)) / (Q(1,5)-Q(1,40))
        a, d = lam.numerator, lam.denominator
        # Exact row inequalities for e^(-cost) and for the product price.
        assert Q(s-1,s)**(s*d) >= Q(4,5)**(5*a) * Q(39,40)**(40*(d-a))
        assert Q(s+2,s)**d >= Q(7,5)**a * Q(21,20)**(d-a)
        assert all(m >= 0 and m/s + b <= w(s) for m, b in lines)
    return lines


def lower_root(target, degree):
    lo, hi = 0, 2*FIX
    rhs = target.numerator * FIX**degree
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree * target.denominator <= rhs:
            lo = mid
        else:
            hi = mid
    assert lo**degree * target.denominator <= rhs < (lo+1)**degree * target.denominator
    return lo


def multiples(base, top):
    a = [FIX]
    for _ in range(top):
        a.append(a[-1]*base//FIX)
    return a


def ceil(q):
    return -((-q.numerator)//q.denominator)


@lru_cache(None)
def payoff(tick):
    # This payoff decreases with the binomial success parameter.
    assert all(a >= b for a,b in zip(REWARD,REWARD[1:]))
    return ceil(Q(SCALE*sum(mark*comb(39,k)*tick**k*(BINS-tick)**(39-k)
                            for k,mark in enumerate(REWARD)),10**6*BINS**39))


def certify():
    lines = supports()
    two = multiples(lower_root(Q(1,4),40),ROWS)
    three = multiples(lower_root(Q(8,27),40),ROWS)
    four = multiples(lower_root(Q(3,4)**4,40),ROWS)
    wide = multiples(FIX*39//40,ROWS)
    tail = multiples(lower_root(Q(4,5)**5/Q(39,40)**40,40*D),ROWS*D)
    product = multiples(lower_root(Q(4,3),D),ROWS*D)
    leaves = Counter()
    least = None
    for h in range(ROWS+1):
        for t in range(ROWS+1-h):
            for f in range(ROWS+1-h-t):
                n = ROWS-h-t-f
                base = (((two[h]*three[t]//FIX)*four[f]//FIX)*wide[n])//FIX
                prod0 = Q(2)**h*Q(5,3)**t*Q(3,2)**f*Q(21,20)**n/NORMAL
                r0 = Q(h,2)+Q(t,3)+Q(f,4)
                u0 = h*w(2)+t*w(3)+f*w(4)
                ux0 = h*w(2)/2 + t*w(3)/3 + f*w(4)/4
                uxx0 = h*w(2)/4 + t*w(3)/9 + f*w(4)/16
                xx0 = Q(h,4)+Q(t,9)+Q(f,16)
                stack = [(0,n*D,0)]
                while stack:
                    lo, hi, depth = stack.pop()
                    # K is the sum of endpoint-chord coordinates in the n wide rows.
                    # At the upper end of this interval the miss probability is smallest.
                    tick = 40*BINS*base*tail[hi]//(39*FIX*FIX)
                    assert 0 < tick < BINS
                    comp = payoff(tick)
                    wide_r = Q(n,40) + Q(7*lo,40*D)
                    r = r0+wide_r
                    wide_u=max(m*wide_r+b*n for m,b in lines)
                    u=u0+wide_u
                    xx=xx0+Q(9,40)*wide_r-Q(n,200)
                    # For each wide row x, the remaining ordered-pair multiplier
                    # r^2-2rx+2x^2-xx decreases with x up to 1/5.
                    pair=u0*r-ux0+wide_u*(r-Q(1,5))
                    wide_mult=r*r-2*r/5+Q(2,25)-xx
                    triple=u0*(r*r-xx)-2*r*ux0+2*uxx0+wide_u*wide_mult
                    assert r >= Q(76,40) and wide_mult >= 0
                    price = Q('.07575')+Q('.00368919')*u+Q('.001237')*pair+Q('.000004')*triple
                    price += prod0*product[lo]/(2000*FIX)
                    gap = (SCALE*price).__floor__()-comp
                    if gap >= 0:
                        leaves[depth] += 1
                        proposal = (gap,h,t,f,lo,hi)
                        least = proposal if least is None else min(least,proposal)
                        continue
                    assert hi-lo > 1, (h,t,f,n,lo,hi,gap)
                    mid = (lo+hi)//2
                    stack.extend([(lo,mid,depth+1),(mid,hi,depth+1)])
    return dict(rows=ROWS,binomial_trials=39,mean_scale=[40,39],allowed_widths=list(range(2,41)),
                count_triples=comb(ROWS+3,3),lower_root_scale=FIX,probability_bins=BINS,
                equivalent_width_five_subdivision=D,certified_intervals=sum(leaves.values()),
                intervals_by_depth=dict(sorted(leaves.items())),smallest_interval_margin_scaled=least,
                margin_scale=SCALE,distinct_binomial_evaluations=payoff.cache_info().currsize,
                role_of_margin='minimum certified box margin after adaptive subdivision, not the extremum')


if __name__ == '__main__':
    print(json.dumps(certify(), indent=2))
