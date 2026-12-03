"""Exact integration controls for the degree-dependent 40-colour argument."""

import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
ELL, MARK = Q(41, 10), Q(3127, 20000)
WEIGHTS = [Q(x, 1000000) for x in (0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358)]
PHI = [Q(1866116, 1000000), *WEIGHTS[1:]]


def price(d, intercept, first, supplement):
    return (intercept + first * d * MARK / ELL
            + Q(".001237") * d * (d - 1) * MARK / ELL**2
            + Q(".000004") * d * (d - 1) * (d - 2) * MARK / ELL**3 + supplement)


def tangent(d):
    return ((1 + Q("2.21978")) * 40 - Q("1.000251") * d
            - (Q(".54978") + Q("1.66975") * MARK) * d / ELL) / Q("9.205306")


def degree_ledger():
    old = lambda d: price(d, Q(".0725"), Q(".0057"), 0)
    new = lambda d, a: price(d, Q(".07575"), a, Q(".0005"))
    largest = (MARK - new(76, 0)) * ELL / (76 * MARK)
    assert all(old(d) <= old(75) < MARK for d in range(76))
    assert new(76, Q(".00368919")) < MARK < new(76, Q(".00368920"))
    assert old(76) > MARK
    assert all(tangent(d) >= tangent(76) > ELL for d in range(77))
    assert 0 < tangent(77) < ELL
    assert Q(".00368919") < largest < Q(".00368920")
    return {key: str(value) for key, value in {
        "degree_75_cost": old(75), "degree_76_using_75_price": old(76),
        "degree_76_cost": new(76, Q(".00368919")), "degree_76_slack": MARK - new(76, Q(".00368919")),
        "largest_76_slope_at_fixed_other_coefficients": largest,
        "degree_76_using_rounded_slope": new(76, Q(".00368920")),
        "degree_75_growth": tangent(75), "degree_76_growth": tangent(76),
        "degree_77_growth": tangent(77)}.items()}


def fills():
    # Forty ordered leaf colours at a star neighbour. Exact occupation recursion.
    counts = [1] + [0] * 40
    for _ in range(40):
        counts = [0] + [j * counts[j] + (41 - j) * counts[j - 1] for j in range(1, 41)]
    assert sum(counts) == 40**40 and counts[40] == factorial(40)
    star = sum((40 - j) * count for j, count in enumerate(counts))
    cancelled = sum(counts[:40])
    assert star == 40 * 39**40
    assert cancelled == 40**40 - factorial(40) < 40**40
    assert sum((40 - j + 2) * counts[j] for j in range(40)) == star + 2 * cancelled
    # A second star with only two leaves separates the uniform and filled exterior laws.
    row = ((40, 39), (1560, 38))
    weighted = sum(n * (s + 2) for n, s in row) / Q(sum(n * s for n, s in row))
    uniform = sum(n * (1 + Q(2, s)) for n, s in row) / sum(n for n, _ in row)
    assert weighted == Q(1601, 1521) != uniform == Q(31199, 29640)
    return {"missing_cancelled_states": str(factorial(40)),
            "unmarked_numerator_after_cancelling_one_positive_width": str(cancelled),
            "two_leaf_weighted_product": str(weighted),
            "two_leaf_uniform_exterior_product": str(uniform)}


def phi_binomial(n, mean):
    p = mean / n
    return sum(weight * comb(n, k) * p**k * (1 - p)**(n-k)
               for k, weight in enumerate(PHI) if k <= n)


def balanced_retained():
    widths = [4] * 60 + [5] * 16
    x = [Q(1, s) for s in widths]
    y = [WEIGHTS[s] / s for s in widths]
    sx, sx2 = sum(x), sum(z*z for z in x)
    pair = sum(v * (sx - z) for v, z in zip(y, x))
    triple = sum(v * ((sx - z)**2 - (sx2 - z*z)) for v, z in zip(y, x))
    charge = (Q(".07575") + Q(".00368919") * sum(y) + Q(".001237") * pair + Q(".000004") * triple
              + Q(".0005") * prod(1 + 2*z for z in x) / (1 + 2 / ELL)**76)
    mean = 40 * Q(3, 4)**6 * Q(4, 5)**2
    result = json.loads((HERE / "Cap77AdversaryReprice.json").read_text())["explicit"]
    original, compressed = phi_binomial(40, mean), phi_binomial(39, mean)
    assert Q(result["original"]["rational"]) == original
    true = Q(result["true_mark"]["rational"])
    assert true < compressed < original < charge
    return {key: float(value) for key, value in {
        "true_mark": true, "original_binomial": original,
        "one_row_binomial": compressed, "new_payment": charge}.items()}


def retained_growth():
    # A necessary order-one hypothesis, computed afresh from their row profiles.
    profiles = [((3,40),(5,16),(6,20)), ((2,20),(5,16),(6,40)),
                ((1,4),(5,72)), ((1,4),(4,18),(6,54)), ((1,4),(5,36),(6,36))]
    def normalised_u(profile):
        assert sum(n for _, n in profile) == 76
        return ELL / 76 * sum(n * WEIGHTS[s] / s for s, n in profile)
    values = [normalised_u(p) for p in profiles]
    witness = []
    for masses in [(1311590,1475850,4187658,3024902,0), (0,4675369,0,2993952,2330679)]:
        assert sum(masses) == 10000000
        average = sum(m * val for m, val in zip(masses, values)) / 10000000
        assert average > MARK
        witness.append(str(average))
    return witness


def positive_price_transfer():
    # Same P,T terms on both sides; all 60 full rows have zero mark.
    u = Q(16)
    supplement = Q(".0005") * 3**16 * Q(21,20)**60 / (1 + 2/ELL)**76
    diff = Q(".07575") + Q(".00368919")*u + supplement - (Q(".0745") + Q(".00412")*u)
    assert Q("-.00565") < diff < Q("-.00564")
    return {"singleton_count": 16, "full_row_count": 60, "new_minus_retained_price": float(diff)}


def compression():
    # Independent exact word counts. Hinges span the convex sequences modulo affine terms.
    q = 4
    lists = [tuple(j for j in range(q) if mask & (1 << j)) for mask in range(1, 1 << q)]
    cases = 0
    for rows in combinations_with_replacement(lists, 4):
        counts = [0] * (q + 1)
        for word in product(*rows):
            counts[q - len(set(word))] += 1
        total = prod(map(len, rows))
        a = sum(i*c for i, c in enumerate(counts))
        denom = (q - 1) * total
        assert 0 <= a <= denom
        nums = [comb(q-1, k) * a**k * (denom-a)**(q-1-k) for k in range(q)]
        assert total * sum(k*t for k, t in enumerate(nums)) == a * denom**(q-1)
        for h in range(q+1):
            actual = sum(max(0, h-k) * t for k, t in enumerate(counts))
            upper = sum(max(0, h-k) * t for k, t in enumerate(nums))
            assert actual * denom**(q-1) <= total * upper
        cases += 1
    assert cases == comb(18,4) == 3060
    # In a 40-colour instance, 73 singleton rows can force 38 distinct labels.
    # Three rows use one forced label and the remaining two labels.
    counts = [0, 0, 0]
    for word in product((0,1,2), repeat=3):
        counts[2 - len(set(word) & {1,2})] += 1
    mean = Q(sum(k*v for k, v in enumerate(counts)), 27)
    delta = Q(counts[0],27) - (1 - mean)
    assert mean == Q(16,27) and delta == Q(1,27)
    return {"four_colour_four_row_profiles": cases, "forced_label_overlap_mean": str(mean),
            "invalid_second_compression_decreasing_hinge_gap": str(delta)}


if __name__ == "__main__":
    assert [PHI[i+1]-PHI[i] for i in range(7)] + [-PHI[7], 0] == sorted(
        [PHI[i+1]-PHI[i] for i in range(7)] + [-PHI[7], 0])
    print(json.dumps({"degree_ledger": degree_ledger(), "graph_fibres": fills(),
                      "balanced_60_16": balanced_retained(), "growth_witness_first_marks": retained_growth(),
                      "old_positive_price_transfer": positive_price_transfer(),
                      "word_checks": compression()}, indent=2))
