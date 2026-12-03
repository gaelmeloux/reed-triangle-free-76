"""Independent rational checks for the old exponential moment chart at cap 83."""
from fractions import Fraction as Q
from math import comb, factorial
import json


def exponential(x):
    """Positive Taylor coefficients, with a geometric majorant for the tail."""
    z = x / 32
    assert 0 <= z < 1
    partial = sum(z**j / factorial(j) for j in range(17))
    remainder = z**17 / factorial(17) / (1 - z / 18)
    return partial**32, (partial + remainder)**32


def binomial(n, mean, j):
    p = mean / n
    return comb(n, j) * p**j * (1-p)**(n-j)


def check_prices():
    rate, time, gamma = map(Q, [".06231124", "2.42736", ".70592"])
    moment_exp = exponential(rate * ((1+time)*43 - 82))[1]
    assert moment_exp < Q("58.774")
    for n in (43, 44):
        x = Q("1.4")
        p0, p1, p2 = (binomial(n, x, j) for j in range(3))
        assert p2 >= p0
        assert (2*p0+p1)*exponential(gamma*x)[0] > Q("2.23")
        assert binomial(n, Q(20), 20)*exponential(gamma*20)[0] > 160000
    assert Q("2.23") / moment_exp > Q(".03794")
    assert 59 / Q(160000) < Q(".0004")
    assert 43 < 7*exponential(Q(82,43))[0]
    assert Q(".03794")*(1+Q(".35")/7)**82 > 1
    assert Q(".03794")*(1+Q(".16328")/4)**82 > 1
    assert exponential(rate*time)[0]-1 > Q(".16328")
    # First three positive terms of s² log(s/(s−1))−s at s=20.
    h = Q(1,2) + Q(1,60) + Q(1,1600)
    assert h > Q(".517")
    assert rate*h - Q(".35")*Q(".0004") > Q(".032")


def round_down(x):
    return Q(x*10**6 // 1, 10**6)


def cover(lo, hi, depth, counts):
    """Check a growth tangent against both exact moment terms on [lo,hi]."""
    k, h, eps = map(Q, [".03794", ".517", ".0004"])
    a = round_down(k*(1 + Q(".032") / hi)**82)
    b = round_down(k*(1 + Q(".16328") / hi)**82)
    if b > 1:
        counts.append(("moment", depth))
        return
    f = round_down(a/(1+a-b))
    assert eps <= f <= 1
    c = round_down((f-eps)/(1-eps))
    intercept = -39 - 82*(1-c)*h/hi
    slope = 43 - 82*c/hi
    if slope <= 0:
        counts.append(("slope", depth))
        return
    z = round_down(1-intercept/slope)
    if lo*sum(z**j/factorial(j) for j in range(13)) > slope:
        counts.append(("growth", depth))
        return
    assert depth < 16
    mid = (lo+hi)/2
    cover(lo, mid, depth+1, counts)
    cover(mid, hi, depth+1, counts)


if __name__ == "__main__":
    check_prices()
    leaves = []
    cover(Q(4), Q(7), 0, leaves)
    print(json.dumps({
        "cap": 83, "palette": 43, "subfull_degree": 82,
        "fixed_moment_time": "2.42736", "fixed_rate": ".06231124",
        "minimum_exponential_rate_in_conditional_bound": ".70592",
        "binomial_dimensions_checked": [43, 44],
        "directed_rounding_denominator": 10**6,
        "method": "13-term positive exponential series on a dyadic activity cover",
        "leaves": len(leaves), "maximum_depth": max(d for _,d in leaves),
        "all_growth_times": True
    }, indent=2))
