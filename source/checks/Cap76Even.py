"""Exact independent cover for the forty-colour theorem at degree 76."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
import json

WEIGHT = (0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358)
PHI = (1866116, *WEIGHT[1:])
TIMES = tuple(map(Q, ('2.20405','2.4','2.6','2.8','3','3.2')))
G = Q('.551314')
B, C, K = Q('.067'), Q('.001025'), Q('.0000545')
ACT, MARK = Q('4.15'), Q('.187')

def exp_bounds(x):
    term = total = Q(1)
    for j in range(1, 26):
        term *= x / j
        total += term
    return total, total + term*x/26/(1-x/27)

EXP = tuple(exp_bounds(x)[1] for x in TIMES)

@cache
def mass(tick):
    den = 40*1024
    return Q(sum(weight*comb(40,j)*tick**j*(den-tick)**(40-j) for j,weight in enumerate(PHI)),
             1000000*den**40)

def cover(ul,uh,rl,rh,depth=0):
    if rh < ul or rl > Q('14.66') + 7*uh or rl > Q('12.26') + Q('11.1')*uh:
        return Counter(outside=1), depth
    pair = max(0,rl-1)*ul
    pay = B + C*pair + K*max(0,rl-2)*pair
    if pay >= 1:
        return Counter(unit=1), depth
    mlo = max(0,(ul-Q('.134')*rh)/Q('.866'))
    ordinary = min(75,40*rh-39*ul)
    local = uh + max(0,40-mlo)*max(0,rh-mlo)
    effective = min(ordinary,local)
    def estimate(d):
        mean = max(Q(0), *(((1+x)*40-d-G*rh-(x-G)*uh)/e for x,e in zip(TIMES,EXP)))
        return mass(min(10240,1024*mean//1))
    if estimate(effective) <= pay:
        return Counter(ordinary=1) if local>=ordinary or estimate(ordinary)<=pay else Counter(singletons=1), depth
    assert depth < 19, (depth,ul,uh,rl,rh)
    counts = Counter()
    levels = [depth]
    for l,h in ((ul,(ul+uh)/2),((ul+uh)/2,uh)):
        for s,t in ((rl,(rl+rh)/2),((rl+rh)/2,rh)):
            data,level=cover(l,h,s,t,depth+1)
            counts.update(data)
            levels.append(level)
    return counts,max(levels)

def main():
    for s in range(1,41):
        x=Q(1,s)
        y=x*Q(WEIGHT[s] if s<len(WEIGHT) else 0,10**6)
        assert 1 <= 40*x-39*y
        assert x <= Q('14.66')/75+7*y
        assert x <= Q('12.26')/75+Q('11.1')*y
        assert y <= Q('.134')*x+Q('.866')*(s==1)
    cover_counts, depth=cover(Q(0),Q(75),Q(0),Q(75))
    exp_lo,exp_hi=exp_bounds(TIMES[0])
    def growth(d,E):
        return ((1+TIMES[0])*40-d-d/ACT*(G+(TIMES[0]-G)*MARK))/E
    mom=B+C*75*74*MARK/ACT**2+K*75*74*73*MARK/ACT**3
    assert growth(75,exp_hi)>ACT and growth(76,exp_hi)>0
    assert growth(76,exp_lo)<ACT and mom<MARK
    print(json.dumps(dict(palette=40,degree_cap=76,activity=str(ACT),mark_limit=str(MARK),
       ordered_pair_price=str(C), ordered_triple_price=str(K), constant=str(B),
       cover=dict(cover_counts),depth=depth,scalar_mark_upper=str(mom),
       scalar_mark_upper_decimal=float(mom),growth_degree75_lower=float(growth(75,exp_hi)),
       growth_degree76_lower=float(growth(76,exp_hi)),unchanged_degree77_subfull_upper=float(growth(76,exp_lo))),indent=2))

if __name__=='__main__':
    main()
