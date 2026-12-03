"""Compare the full integer stop-loss curves by exact enumeration of finite lists."""
from itertools import combinations_with_replacement
from math import comb, prod
import json


def compare(q, lists):
    # Mask-law counts from actual choices, before any coupon decoupling.
    counts = {0: 1}
    for row in lists:
        following = {}
        for used, weight in counts.items():
            choices = row
            while choices:
                bit = choices & -choices
                new = used | bit
                following[new] = following.get(new, 0) + weight
                choices -= bit
        counts = following
    mass = prod(row.bit_count() for row in lists)
    assert sum(counts.values()) == mass
    actual = [0] * (q + 1)
    p = [0] * q
    for used, weight in counts.items():
        actual[q - used.bit_count()] += weight
        for i in range(q):
            if not used >> i & 1:
                p[i] += weight

    independent = [1]
    for miss in p:
        new = [0] * (len(independent) + 1)
        for j, weight in enumerate(independent):
            new[j] += (mass - miss) * weight
            new[j+1] += miss * weight
        independent = new
    mean_numerator = sum(p)
    binomial = [comb(q, j) * mean_numerator**j * (q*mass - mean_numerator)**(q-j)
                for j in range(q+1)]

    def tail(weights, k):
        return sum((j-k)*weights[j] for j in range(k+1, q+1))

    assert tail(actual, 0)*mass**(q-1) == tail(independent, 0)
    assert tail(independent, 0)*q**q == tail(binomial, 0)
    for k in range(1, q):
        assert tail(actual, k)*mass**(q-1) <= tail(independent, k)
        assert tail(independent, k)*q**q <= tail(binomial, k)


if __name__ == "__main__":
    by_palette = {}
    for q in range(1, 5):
        cases = 0
        for d in range(6):
            for lists in combinations_with_replacement(range(1, 1 << q), d):
                compare(q, lists)
                cases += 1
        by_palette[q] = cases
    print(json.dumps(dict(multisets=sum(by_palette.values()), by_palette=by_palette,
                          maximum_draws=5), indent=2))
