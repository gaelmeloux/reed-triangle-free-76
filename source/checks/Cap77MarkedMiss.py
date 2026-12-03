"""Exact controls for the marked-miss identity and the conditional binomial bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import comb


weights = [Fraction(x, 1_000_000) for x in
           (0, 1_000_000, 133884, 59219, 31221, 16503, 7420, 2358)]


def weight(n):
    return weights[n] if n < len(weights) else Fraction(0)


def binomial(n, p, reward):
    return sum(comb(n, k) * p**k * (1-p)**(n-k) * reward(k) for k in range(n+1))


def deferred(n, draws, h, reward):
    # An arbitrary number of homogeneous rows hit one of j missing labels with
    # probability j/n. Only the preceding draws go through convex comparison.
    values = [reward(k) for k in range(n+1)]
    for _ in range(h):
        values = [values[0]] + [((n-j)*values[j] + j*values[j-1])/n
                                for j in range(1, n+1)]
    for j in reversed(range(n-1)):
        values[j] = max(values[j], 2*values[j+1]-values[j+2])
    return binomial(n, Fraction(n-1, n)**(draws-h), values.__getitem__)


def finite_checks():
    systems = assignments = 0
    for q in range(1, 5):
        colours = set(range(q))
        all_rows = [tuple(c for c in colours if bits & (1 << c)) for bits in range(1 << q)]
        for d in range(4):
            for rows in combinations_with_replacement(all_rows, d):
                systems += 1
                total = Fraction(0)
                for draw in product(*rows):
                    assignments += 1
                    total += weight(q - len(set(draw)))
                conditioned = Fraction(0)
                for c in colours:
                    reduced = [tuple(j for j in row if j != c) for row in rows]
                    for draw in product(*reduced):
                        n = q - len(set(draw))
                        conditioned += weight(n) / n
                assert total == conditioned
    return dict(systems=systems, assignments=assignments)


def misses(n, draws):
    counts = Counter({n: 1})
    for _ in range(draws):
        nxt = Counter()
        for k, v in counts.items():
            nxt[k] += (n-k)*v
            if k:
                nxt[k-1] += k*v
        counts = nxt
    assert sum(counts.values()) == n**draws
    return sum(v*weight(k) for k, v in counts.items()) / n**draws


def interval(x):
    scale = 10**9
    floor = (x.numerator*scale) // x.denominator
    return [floor, floor+1]


def profile(m):
    # Distinct singleton labels, followed by identical rows on their complement.
    n = 40-m
    draws = 76-m
    p = Fraction(n-1, n)**draws
    p_cond = Fraction(n-2, n-1)**draws
    old = binomial(n, p, lambda k: 2-weight(2) if k == 0 else weight(k))
    marked = n*p*binomial(n-1, p_cond, lambda k: weight(k+1)/(k+1))
    earlier_four = deferred(n, draws, 4, lambda k: weight(k) if k else Fraction(1))
    marked_four = n*p*deferred(n-1, draws, 4, lambda k: weight(k+1)/(k+1))
    marked_all = n*p*deferred(n-1, draws, draws, lambda k: weight(k+1)/(k+1))
    reciprocal = m + Fraction(draws, n)
    pair = m*(reciprocal-1)
    triple = m*((reciprocal-1)**2-(m-1+Fraction(draws, n*n)))
    payment = Fraction(".0709") + Fraction(".001102")*pair + Fraction(".0000325")*triple
    actual = misses(n, draws)
    assert actual == marked_all <= min(old, marked, marked_four, earlier_four)
    if m == 17:
        assert marked_four < marked < payment < earlier_four < old
        assert marked < Fraction(437, 1000) < Fraction(695, 1000) < old
    if m == 0:
        assert old < Fraction(36, 1000) < Fraction(40, 1000) < marked
    return dict(singletons=m, identical_rows=draws, identical_row_size=n,
                true_mark=interval(actual), earlier_prefix=interval(old),
                earlier_four_deferred=interval(earlier_four),
                marked_conditional=interval(marked), marked_four_deferred=interval(marked_four),
                marked_all_deferred=interval(marked_all), inherited_payment=interval(payment))


if __name__ == "__main__":
    print(json.dumps(dict(finite=finite_checks(), interval_scale=10**9,
                          profiles=[profile(17), profile(0)]), indent=2))
