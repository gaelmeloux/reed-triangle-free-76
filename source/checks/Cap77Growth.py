"""Exact growth tangent and all-order obstruction for 40 colours and 76 draws."""
import json
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod

ELL, F = Q("4.1"), Q(".182")
TIME, A, B, C = map(Q, ("2.21978", ".000251", ".54978", "1.66975"))
W = tuple(map(Q, ("0", "1", ".133884", ".059219", ".031221", ".016503", ".007420", ".002358"))) + (Q(0),) * 33

# Each pair is (row size, multiplicity); singleton rows have distinct labels.
LAW = (
    (1311590, 0, ((3, 40), (5, 16), (6, 20))),
    (1475850, 0, ((2, 20), (5, 16), (6, 40))),
    (4187658, 4, ((5, 72),)),
    (3024902, 4, ((4, 18), (6, 54))),
)
TIGHT_LAW = (
    (4675369, 0, ((2,20), (5,16), (6,40))),
    (2330679, 4, ((5,36), (6,36))),
    (2993952, 4, ((4,18), (6,54))),
)
UNIT = 10**7


def growth(f, d=76):
    assert TIME <= A + B + C * W[1]
    for s in range(2, 41):
        x = Q(1, s)
        # Terms of s² log(s/(s-1))-s, including a geometric upper bound on the tail.
        h = sum(x**j / (j + 2) for j in range(25)) + x**25 / (27 * (1 - x))
        assert h < A * s + B + C * W[s]
    et = sum(TIME**j / factorial(j) for j in range(30))
    et += TIME**30 / factorial(30) / (1 - TIME / 31)
    lower = ((1 + TIME) * 40 - (1 + A) * d - (B + C * f) * d / ELL) / et
    return lower


@cache
def check_system(m, groups):
    n = 40 - m
    misses = [Q(0)] * m + [Q(1)] * n
    sizes = [(1, m)] if m else []
    sizes.extend(groups)
    expected = Q(n)
    assert sum(count for _, count in sizes) == 76
    for s, count in groups:
        assert s * count % n == 0
        expected *= Q(s - 1, s) ** (s * count // n)
        for i in range(count):
            row = {m + (i * s + j) % n for j in range(s)}
            assert len(row) == s and 0 <= min(row) <= max(row) < 40
            for j in row:
                misses[j] *= Q(s - 1, s)
    assert expected == sum(misses)

    # Independent of the row-by-row recurrence in Lean. Select multiplicities
    # for each size and count the subsets using their binomial coefficients.
    us, vs = [Q(0)] * 77, [Q(0)] * 77
    for counts in product(*(range(t + 1) for _, t in sizes)):
        k = sum(counts)
        if not k:
            continue
        ways = prod(comb(t, j) for (_, t), j in zip(sizes, counts))
        inv = prod(Q(1, s) ** j for (s, _), j in zip(sizes, counts))
        mass = ways * inv / comb(76, k)
        us[k] += mass
        vs[k] += mass * sum(W[s] * j for (s, _), j in zip(sizes, counts)) / k
    return expected, us, vs


def verify(law, f, lo, hi):
    assert sum(m for m, _, _ in law) == UNIT
    stats = [(Q(mass, UNIT), *check_system(m, groups)) for mass, m, groups in law]
    mean = sum(p * a for p, a, _, _ in stats)
    assert lo < mean < hi
    u = [ELL**k * sum(p * a[k] for p, _, a, _ in stats) for k in range(1, 77)]
    v = [ELL**k * sum(p * a[k] for p, _, _, a in stats) for k in range(1, 77)]
    assert max(u) < 1 and max(v) < f
    return dict(mark_limit=str(f), true_witness_mean=str(mean), true_witness_decimal=float(mean),
                largest_normalized_unmarked=float(max(u)), unmarked_order=u.index(max(u))+1,
                largest_normalized_marked=float(max(v)), marked_order=v.index(max(v))+1,
                verified_orders=76, component_means=[str(a) for _, a, _, _ in stats])


def main():
    tight_growth = growth(Q(".15635"))
    full = growth(Q(".15635"), d=77)
    assert growth(F) > Q("4.013762") and tight_growth > ELL and full > Q("3.96986")
    print(json.dumps(dict(
        colours=40, degree=76, activity=str(ELL),
        growth_lower=float(growth(F)), **verify(LAW, F, Q("4.0142595"), Q("4.01426")),
        sufficient_mark_limit=".15635", growth_at_sufficient_limit=float(tight_growth),
        full_degree_growth_at_sufficient_limit=float(full),
        smaller_budget_obstruction=verify(TIGHT_LAW, Q(".15665"), Q("4.09995"), Q("4.09996")),
    ), indent=2))


if __name__ == "__main__":
    main()
