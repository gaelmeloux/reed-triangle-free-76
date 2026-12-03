"""Ternary rational interval replay of the 39-trial scalar claim at all widths."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

from Cap77NoFourChordIndependent import PHI, SW, exp_lower, floor, log_interval

PREC = 10**8


@lru_cache(None)
def bernstein(n, tick):
    assert 0 < tick < PREC
    return F(sum(v * comb(n, j) * tick**j * (PREC-tick)**(n-j)
                 for j, v in enumerate(PHI)), 10**6 * PREC**n)


def main():
    mark = lambda s: F(SW[s], 10**6*s)
    tangent = (mark(5)-mark(6))/(F(1,5)-F(1,6))
    intercept = mark(5)-tangent/5
    assert all(tangent/s+intercept <= mark(s) for s in range(5,41))
    charge = {s: s*log_interval(F(s,s-1))[1] for s in (2,3,4,5,40)}
    gain = {s: log_interval(F(s+2,s))[0] for s in (2,3,4,5,40)}
    norm = 76*log_interval(F(61,41))[1]
    groups=0
    leaves=Counter()
    minimum=None
    for fours in range(77):
        for threes in range(77-fours):
            for twos in range(77-fours-threes):
                counts={2:twos, 3:threes, 4:fours}
                m=76-sum(counts.values())
                r0=sum(F(cnt,s) for s,cnt in counts.items())
                squares0=sum(F(cnt,s*s) for s,cnt in counts.items())
                u0=sum(cnt*mark(s) for s,cnt in counts.items())
                diag0=sum(cnt*mark(s)/s for s,cnt in counts.items())
                quad0=sum(cnt*mark(s)/s**2 for s,cnt in counts.items())
                c0=sum(cnt*charge[s] for s,cnt in counts.items())+m*charge[40]
                g0=sum(cnt*gain[s] for s,cnt in counts.items())+m*gain[40]-norm
                stack=[(F(0),F(m),0)]
                while stack:
                    a,b,lev=stack.pop()
                    p=F(40,39)*exp_lower(-(c0+b*(charge[5]-charge[40]))/40)
                    upper=bernstein(39,floor(PREC*p))
                    rem=F(m,40)+F(7,40)*a
                    r=r0+rem
                    ur=max(0,m*intercept+tangent*rem)
                    pair=u0*r-diag0+ur*(r-F(1,5))
                    # Bound sum x_j^2 on the wide rows simply by r'/5.
                    # Dropping the restored positive diagonal x_i^2 in each
                    # marked triple then gives this weaker lower bound.
                    sq=squares0+rem/5
                    wide_mult=(r-F(1,5))**2-sq
                    assert wide_mult>=0
                    triple=u0*(r*r-sq)-2*r*diag0+quad0+ur*wide_mult
                    lower=F(7575,100000)+F(368919,10**8)*(u0+ur)
                    lower+=F(1237,10**6)*pair+F(4,10**6)*triple
                    lower+=exp_lower(g0+a*(gain[5]-gain[40]))/2000
                    slack=floor((lower-upper)*10**12)
                    if slack >= 0:
                        leaves[lev]+=1
                        minimum=slack if minimum is None else min(minimum,slack)
                        continue
                    assert lev<12, (twos,threes,fours,str(a),str(b),slack)
                    d=(b-a)/3
                    stack.extend([(a,a+d,lev+1),(a+d,b-d,lev+1),(b-d,b,lev+1)])
                groups+=1
    # Another trial, keeping the same full mean and polynomial payment, fails at all fours.
    u=76*mark(4)
    payment=F(7575,100000)+F(368919,10**8)*u+F(1237,10**6)*75*u/4
    payment+=F(4,10**6)*75*74*u/16+(F(3,2)/F(61,41))**76/2000
    p_up=F(112323,10**6)
    assert p_up**5 >= F(3,4)**38
    excess=bernstein(40,int(PREC*p_up))-payment
    assert excess>F(28,100000)
    print(json.dumps(dict(count_triples=groups, trials=39, intervals=sum(leaves.values()),
                          intervals_by_depth=dict(sorted(leaves.items())), slack_scale=10**12,
                          minimum_box_slack=minimum, refused_40_trial_excess_lower_nano=floor(excess*10**9)),
                     indent=2))


if __name__ == '__main__':
    main()
