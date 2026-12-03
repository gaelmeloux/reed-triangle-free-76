"""Independent rational logarithm/exponential replay on a ternary subdivision."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

SW = [0,1000000,133884,59219,31221,16503,7420,2358]+[0]*33
PHI = [2000000-SW[2]]+SW[1:8]
LD = 10**10
ED = 10**25
PD = 10**6


def floor(q):
    return q.numerator//q.denominator


def ceil(q):
    return -floor(-q)


def log_interval(value):
    # 2 atanh(z) = log(value). The remaining terms form a geometric majorant.
    z = (value-1)/(value+1)
    assert 0 <= z < 1
    lo = sum(2*z**(2*j+1)/(2*j+1) for j in range(20))
    hi = lo+2*z**41/(41*(1-z*z))
    return F(floor(LD*lo),LD), F(ceil(LD*hi),LD)


def exp_lower(a):
    n = 2**21
    b = floor(ED*(1+a/n))
    assert b > 0
    for _ in range(21):
        b = b*b//ED
    return F(b, ED)


@lru_cache(None)
def binomial(q):
    assert 0<q<PD
    vals = [comb(40,k)*q**k*(PD-q)**(40-k) for k in range(8)]
    return F(sum(x*y for x,y in zip(vals,PHI)),10**6*PD**40)


def main():
    # Only the supporting line through 5 and 6 and the zero line are needed here.
    mark = lambda s: F(SW[s], s*10**6)
    slope = (mark(5)-mark(6))/(F(1,5)-F(1,6))
    off = mark(5)-slope/5
    assert all(slope/s+off<=mark(s) for s in range(5,41)) and slope>0
    charge = {s: s*log_interval(F(s,s-1))[1] for s in (2,3,5,40)}
    gain = {s: log_interval(F(s+2,s))[0] for s in (2,3,5,40)}
    norm = 76*log_interval(F(61,41))[1]
    # c(x) = sum_{j>=0} x^j/(j+1) is convex. log(1+2x) is concave.
    # Thus the same endpoint chord bounds the two in the required directions.
    groups=0
    leaves=Counter()
    minimum=None
    for ternary in range(77):
        for binary in range(77-ternary):
            m = 76-binary-ternary
            r0 = F(binary,2)+F(ternary,3)
            u0 = binary*mark(2)+ternary*mark(3)
            c0 = binary*charge[2]+ternary*charge[3]+m*charge[40]
            g0 = binary*gain[2]+ternary*gain[3]+m*gain[40]-norm
            top = F(1, 2 if binary else 3 if ternary else 5)
            stack = [(F(0),F(m),0)]
            while stack:
                a,b,lev = stack.pop()
                uppercost = c0 + b*(charge[5]-charge[40])
                gp = floor(PD*exp_lower(-uppercost/40))
                high = binomial(gp)
                rem = F(m,40)+a*F(7,40)
                r = r0+rem
                u = u0+max(0,m*off+slope*rem)
                assert r-2*top>0 and u>=0
                # Bound the two diagonals in the ordered pair/triple sums.
                price = F(745,10000)+u*(F(412,100000)+
                    (r-top)*(F(1237,10**6)+F(4,10**6)*(r-2*top)))
                price += exp_lower(g0+a*(gain[5]-gain[40]))/2000
                slack = floor((price-high)*10**9)
                if slack>=0:
                    leaves[lev]+=1
                    minimum = slack if minimum is None else min(minimum,slack)
                    continue
                assert lev<10, (binary,ternary,str(a),str(b),slack)
                d = (b-a)/3
                stack.extend([(a,a+d,lev+1),(a+d,b-d,lev+1),(b-d,b,lev+1)])
            groups+=1
    # At all width four, compare the very same binomial upper comparison
    # (as a number) to the exact payment. This does not lower-bound E[w(X)].
    exact = F(745,10000)+F(412,100000)*76*mark(4)+F(1237,10**6)*76*75*mark(4)/4
    exact += F(4,10**6)*76*75*74*mark(4)/16 + (F(3,2)/F(61,41))**76/2000
    p4 = next(q for q in range(100000,120000) if F(q,PD)**5 >= F(3,4)**38)
    control = binomial(p4)-exact
    assert control>F(128,100000)
    print(json.dumps(dict(verified_count_pairs=groups,ternary_intervals=sum(leaves.values()),
                          intervals_by_depth=dict(sorted(leaves.items())),minimum_box_slack_nano=minimum,
                          distinct_binomial_values=binomial.cache_info().currsize,
                          width_four_control_p_upper=[p4,PD],
                          pure_four_gap_lower_nano=floor(control*10**9)),indent=2))


if __name__ == '__main__':
    main()
