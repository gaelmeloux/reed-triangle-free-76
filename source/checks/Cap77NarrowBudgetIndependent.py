"""Independent verification of both rebalanced conditional prices and degree-specific costs."""
from fractions import Fraction as F
from math import prod
import json

from Cap77NarrowIndependent import conditional, direct


def cost(degree,coeffs):
    f=F(3127,20000);a=F(41,10)
    return coeffs[0]+sum(v*prod(degree-i for i in range(k))*f/a**k for k,v in enumerate(coeffs[1:],1))


def check(d,c,s,small,large,uncovered):
    coeffs=(F(c),F(s),F(1237,10**6),F(4,10**6))
    known=dict(zip(range(10,23),(75,74,74,73,72,71,71,71,71,71,71,72,73)))
    existing=[m for m in range(77) if m not in set(small)|set(large)|set(uncovered)]
    for m in existing:
        assert ((m==0 and d<=75) or 1<=m<=9 or m>=23 or d<=known[m])
        assert coeffs[0]+m*coeffs[1]>=F(169,2000)
    assert set(small).isdisjoint(large)
    actual=[(method(m,d,*coeffs[:2])) for method,indices in [(direct,small),(conditional,large)] for m in indices]
    budget=cost(d,coeffs);reserve=F(1,2000) if d==76 else F(0)
    assert all(cost(j,coeffs)<=budget for j in range(1,d+1))
    assert budget+reserve<F(3127,20000)
    return dict(degree=d,domain_excluding=uncovered,refined=actual,inherited=len(existing),
                price=str(budget),reserved_product=str(reserve),slack=str(F(3127,20000)-budget-reserve))


if __name__=='__main__':
    lower=check(75,'.0725','.0057',[0,1,2,11,12,13,14],range(15,23),[])
    top=check(76,'.0645','.00757',[1,2,10,11,12,13],range(14,23),[0])
    print(json.dumps([lower,top],indent=2))
