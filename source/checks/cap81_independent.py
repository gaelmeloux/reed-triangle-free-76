"""A second cover of the 42-colour scalar domain. Uses square subdivision
and integer binomial numerators, independently of the triple-law checker."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
import json


def upper_exp(t):
    u = t / 16
    partial = sum(u**i / factorial(i) for i in range(13))
    tail = u**13 / factorial(13) / (1 - u / 14)
    return (partial + tail)**16


times = list(map(F, ("2.20405", "2.4", "2.6", "2.8", "3", "3.2")))
denoms = [F(-(-upper_exp(t)*100000 // 1), 100000) for t in times]
weights = [1866116, 1000000, 133884, 59219, 31221, 16503, 7420, 2358]
g, growth, moment = map(F, (".551314", "4.3", ".1738"))
base, pair, triple = map(F, (".06125", ".0009", ".000054"))


@cache
def binomial_upper(ticks):
    # The argument of the decreasing polynomial is rounded down to 1/512.
    n = 42 * 512
    return F(sum(w * comb(42, j) * ticks**j * (n-ticks)**(42-j)
                 for j, w in enumerate(weights)), 10**6 * n**42)


def run():
    for s in range(1, 43):
        w = F(weights[s], 10**6) if s < len(weights) else 0
        assert s <= 42 - 41*w
        assert 1 <= F("15.71")*s/80 + 7*w
        assert 1 <= F("13.08")*s/80 + F("11.1")*w
    stack = [(F(0), F(0), F(80), 0)]
    leaves = [0, 0, 0]
    max_depth = 0
    while stack:
        u, r, side, depth = stack.pop()
        max_depth = max(max_depth, depth)
        assert depth <= 20
        u1, r1 = u+side, r+side
        if u > r1 or r > min(F("15.71")+7*u1, F("13.08")+F("11.1")*u1):
            leaves[0] += 1
            continue
        p = u * max(0, r-1)
        payment = base + p * (pair + triple*max(0, r-2))
        if payment >= 1:
            leaves[1] += 1
            continue
        loss = min(80, 42*r1-41*u) + g*r1
        lower = max(0, *((42*(1+t)-loss-(t-g)*u1)/d for t, d in zip(times,denoms)))
        if binomial_upper(min(42*512, int(512*lower))) <= payment:
            leaves[2] += 1
            continue
        half = side / 2
        stack.extend((u+du, r+dr, half, depth+1) for du in (0, half) for dr in (0, half))
    t = times[0]
    def growth_at(d):
        return (42*(1+t)-d-d/growth*(g+(t-g)*moment))/denoms[0]
    cost = base + pair*80*79*moment/growth**2 + triple*80*79*78*moment/growth**3
    assert growth_at(80) > growth and growth_at(81) > 0 and cost < moment
    return dict(square_leaves=sum(leaves), infeasible=leaves[0], unit=leaves[1],
                binomial=leaves[2], depth=max_depth, moment=str(cost),
                growth80_lower=str(growth_at(80)), growth81_lower=str(growth_at(81)))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
