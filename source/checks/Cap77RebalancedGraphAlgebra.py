"""Exact payment arithmetic and an independent replay of filling-weighted averaging."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, factorial, prod


def budget(degree, base, first):
    activity, mark = Q("4.1"), Q(".15635")
    falling = [degree, degree*(degree-1), degree*(degree-1)*(degree-2)]
    prices = [first, Q(".001237"), Q(".000004")]
    terms = [coefficient * n * mark / activity**k
             for k, (coefficient, n) in enumerate(zip(prices, falling), start=1)]
    alternate = sum(coefficient * factorial(k) * comb(degree, k) * mark / activity**k
                    for k, coefficient in enumerate(prices, start=1))
    assert sum(terms) == alternate
    charge = Q(0)
    if degree == 76:
        expansion = sum(comb(degree, k) * (2/activity)**k for k in range(degree+1))
        assert expansion == (Q(61, 41))**degree
        charge = expansion/(2000 * Q(61, 41)**76)
        assert charge == Q(1, 2000)
    total = base+sum(terms)+charge
    return {"base": str(base), "ordered_terms": [str(z) for z in terms],
            "product": str(charge), "total": str(total), "slack": str(mark-total)}


def finite_weight_test():
    # Neighbours 0,1,2 are independent. Vertices 3,4,5 form the exterior.
    contacts = [(0, 3), (0, 4), (0, 5), (1, 3), (2, 4), (2, 5)]
    palette = range(3)
    w = [Q(0), Q(1), Q(".133884"), Q(".059219")]
    raw = Q(0)
    total_product = Q(0)
    signatures = Counter()
    for f in product(palette, repeat=6):
        if any(f[u] == f[v] for u, v in contacts):
            continue
        raw += w[3-len(set(f[:3]))]
        widths = [len(set(palette) - {f[v] for u, v in contacts if u == i}) for i in range(3)]
        total_product += prod(1+Q(2, s) for s in widths)
        signatures[f[3:]] += 1
    fibre_mark = fibre_product = Q(0)
    unweighted = []
    zero = 0
    masses = []
    for exterior in product(palette, repeat=3):
        rows = [set(palette) - {exterior[v-3] for u, v in contacts if u == i} for i in range(3)]
        size = prod(map(len, rows))
        assert size == signatures[exterior]
        masses.append(size)
        if not size:
            zero += 1
            continue
        conditional = sum(w[3-len(set(g))] for g in product(*map(sorted, rows))) / size
        unweighted.append(conditional)
        fibre_mark += size*conditional
        fibre_product += size*prod(1+Q(2,len(row)) for row in rows)
    total = sum(masses)
    assert raw == fibre_mark and total_product == fibre_product and zero > 0
    wrong = sum(unweighted)/len(unweighted)
    assert raw/total != wrong
    return {"palette": 3, "exterior_words": 27, "empty_fibres": zero, "states": total,
            "multiplicities": sorted(set(masses)), "weighted_mark": str(raw/total),
            "unweighted_positive_fibre_mark": str(wrong),
            "weighted_unnormalized_product_observable": str(total_product/total)}


if __name__ == "__main__":
    low = budget(75, Q(".0725"), Q(".0057"))
    full = budget(76, Q(".07575"), Q(".00368919"))
    assert low["total"] == "21549314087/137842000000"
    assert full["total"] == "538789823198507/3446050000000000"
    assert full["slack"] == "94301493/3446050000000000"
    for d in range(76):
        assert Q(budget(d, Q(".0725"), Q(".0057"))["total"]) <= Q(low["total"])
    activity, mark, scale = Q("4.1"), Q(".15635"), Q("9.205306")
    def reward(d):
        return (1+Q("2.21978"))*40-Q("1.000251")*d-d/activity*(Q(".54978")+Q("1.66975")*mark)
    assert reward(77) > 0 and reward(76) >= scale*activity and reward(77) < scale*activity
    print(json.dumps({"through_75": low, "at_76": full,
                      "growth_surplus_at_76_scaled": str(reward(76)-scale*activity),
                      "growth_surplus_at_77_scaled": str(reward(77)-scale*activity),
                      "positive_reward_at_77_scaled": str(reward(77)),
                      "finite_graph_weight_test": finite_weight_test()}, indent=2))
