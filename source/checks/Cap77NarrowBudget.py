"""Filling-weighted marked deletion costs for the rebalanced narrow-row payments."""
from fractions import Fraction as Q
import json

from Cap77Narrow import boxed, original


DOMAINS = [75] + [76]*9 + [75,74,74,73,72,71,71,71,71,71,71,72,73] + [76]*4


def verify(d,constant,first,original_cases,marked_cases,zero):
    results=[]
    for m in range(int(not zero),27):
        if m in original_cases:
            results.append(dict(method='original',**original(m,d,constant,first)))
        elif m in marked_cases:
            results.append(dict(method='marked',**boxed(m,d,constant,first)))
        else:
            assert DOMAINS[m]>=d and constant+first*m>=Q('.0845')
            results.append(dict(m=m,method='previous price'))
    assert constant+first*27>=Q('.0845')
    assert Q('.0845')+Q('.001237')*27*26+Q('.000004')*27*26*25>1
    f=Q('.15635');ell=Q('4.1')
    budget=constant+first*d*f/ell+Q('.001237')*d*(d-1)*f/ell**2+Q('.000004')*d*(d-1)*(d-2)*f/ell**3
    assert budget+(Q(1,2000) if d==76 else 0)<=f
    return dict(degree=d,constant=str(constant),first=str(first),zero_singletons=zero,
                graph_price=str(budget),graph_price_decimal=float(budget),table=results)


if __name__=='__main__':
    low=verify(75,Q('.0725'),Q('.0057'),{0,1,2,11,12,13,14},set(range(15,23)),True)
    top=verify(76,Q('.0645'),Q('.00757'),{1,2,10,11,12,13},set(range(14,23)),False)
    print(json.dumps(dict(through_75=low,through_76_positive_singleton=top),indent=2))
