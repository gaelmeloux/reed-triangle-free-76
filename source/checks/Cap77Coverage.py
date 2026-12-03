"""Reconcile the independently checked ranges for the cap-77 marked induction."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb
import hashlib
import json
from pathlib import Path


CHECKS = Path(__file__).resolve().parent
PALETTE = 40
DEGREE = 76
MARK = F("0.15635")
receipts = {}


def load(name):
    data = (CHECKS / (name + ".json")).read_bytes()
    receipts[name] = hashlib.sha256(data).hexdigest()
    return json.loads(data)


def old_limits():
    base = load("Cap77SplitMark")
    limits = {int(m): row["degree"] for m, row in base["partial_degree_cover"].items()}
    for m in map(int, base["independent_cover"]):
        limits[m] = 75 if m == 0 else DEGREE
    for m in range(base["singleton_only_payment_from"], DEGREE + 1):
        limits[m] = DEGREE

    primary = load("Cap77Narrow")
    replay = load("Cap77NarrowIndependent")
    for first, second in (("original", "direct"), ("conditional", "conditional")):
        new = {(r["m"], r["degree"]) for r in primary[first]}
        assert new == {(r["m"], r["degree"]) for r in replay[second]}
        for m, degree in new:
            limits[m] = max(limits[m], degree)
    assert set(limits) == set(range(DEGREE + 1))
    return limits


def check_graph_prices():
    primary = load("Cap77NarrowBudget")
    replay = load("Cap77NarrowBudgetIndependent")
    for record, audit in zip(primary.values(), replay, strict=True):
        d = record["degree"]
        assert d == audit["degree"]
        assert audit["domain_excluding"] == ([] if record["zero_singletons"] else [0])
        assert [x["m"] for x in record["table"]] == list(range(len(audit["domain_excluding"]), 27))
        refined = {x["m"] for x in record["table"] if x["method"] != "previous price"}
        assert refined == {x["m"] for x in audit["refined"]}
        coeff = [F(record["first"]), F(".001237"), F(".000004")]
        value = F(record["constant"])
        scaled = MARK
        for k, c in enumerate(coeff):
            scaled *= (d - k) / F("4.1")
            value += c * scaled
        assert value == F(record["graph_price"]) == F(audit["price"])
        assert value + F(audit["reserved_product"]) < MARK
    return {r["degree"]: r["graph_price"] for r in primary.values()}


def common_shift():
    tilt = load("Cap77NarrowTilt")
    audit = load("Cap77NarrowTiltIndependent")
    for key, expected in (("low", [1, 2]), ("middle", list(range(10, 23)))):
        assert [r["m"] for r in tilt[key]] == [r["m"] for r in audit[key]] == expected
    assert F(tilt["constant"]) == F(".0745") and F(tilt["first"]) == F(".00412")
    price = F(tilt["graph_cost"]) + F(1, 2000)
    assert price < MARK
    balance = load("Cap77RowBalance")
    independent = load("Cap77RowBalanceIndependent")
    assert balance["profiles"] == sum(independent["profiles"].values()) == 77 * 78 // 2
    assert F(balance["minimum_margin"]) > F(".00003112")
    # On widths four and five, the shifted correction is bounded by the new one.
    u45 = DEGREE * max(F(".031221") / 4, F(".016503") / 5)
    assert F("-.012") + F(".00481") * u45 <= F("-.010") + F(".00412") * u45
    return price


def final_cover(limits, low_cost):
    pos = load("Cap77NarrowBinary")
    alt = load("Cap77PositiveAudit")
    shapes = load("Cap77PositiveAuditShapeMatch")
    zero = load("Cap77RetainedChord")
    zero_alt = load("Cap77RetainedChordIndependent")
    planes = load("Cap77WidthPlanes")["one_retained"]
    ledger = load("Cap77RebalancedGraphAlgebra")
    assert pos["degree"] == alt["degree"] == zero["rows"] == DEGREE
    assert F(pos["constant"]) == F(alt["positive_constant"]) == F(planes["constant"]) == F(".07575")
    assert F(pos["first"]) == F(alt["positive_first"]) == F(planes["first"]) == F(".00368919")
    assert F(pos["pair"]) == F(alt["ordered_pair"]) == F(".001237")
    assert F(pos["triple"]) == F(alt["ordered_triple"]) == F(".000004")
    assert zero["allowed_widths"] == list(range(2, PALETTE + 1))
    assert zero["binomial_trials"] == zero_alt["trials"] == planes["trials"] == PALETTE - 1
    assert planes["maximum_four"] == DEGREE
    assert zero["mean_scale"] == [PALETTE, PALETTE-1]
    assert zero["count_triples"] == zero_alt["count_triples"] == comb(DEGREE+3, 3)
    assert sum(zero["intervals_by_depth"].values()) == zero["certified_intervals"]
    assert sum(zero_alt["intervals_by_depth"].values()) == zero_alt["intervals"]
    assert F(planes["minimum_box_slack"]) > 0 and zero_alt["minimum_box_slack"] > 0
    assert [r["m"] for r in pos["low"]] == [r["m"] for r in alt["low"]] == [1, 2]
    intermediate = list(range(10, 23))
    assert [r["m"] for r in pos["middle"]] == [r["m"] for r in alt["middle"]] == intermediate
    covered = {0, 1, 2}
    triples = 0
    for row, audit in zip(pos["middle"], alt["middle"], strict=True):
        m = row["m"]
        assert row["n_range"] == [PALETTE-m, PALETTE-1]
        assert row["binary_range"] == [0, DEGREE-m]
        assert audit["eligible_colours_and_binary_counts"] == {
            str(n): DEGREE-m+1 for n in range(PALETTE-m, PALETTE)}
        triples += m*(DEGREE-m+1)
        covered.add(m)
    assert triples == alt["distinct_forced_and_binary_domains"]
    for m in set(range(DEGREE+1)) - covered:
        assert limits[m] == DEGREE
        assert F(pos["constant"]) + m*F(pos["first"]) >= F(".0845")
        covered.add(m)
    assert covered == set(range(DEGREE+1))
    primary_counts = pos["binary_signature_counts"]
    projected_counts = {h for row in pos["middle"] for h in row["graph_leaves_by_binary_count"]}
    independent_counts = {h for row in alt["middle"] for h in row["projected_leaves_by_binary_count"]}
    assert independent_counts <= projected_counts == set(primary_counts)
    assert set(shapes) == projected_counts | {"0"} and shapes["0"]["signature_count"] == 1
    assert all(shapes[h]["signature_count"] == primary_counts[h] for h in projected_counts)
    assert sum(sum(row["leaves"].values()) for row in pos["middle"]) == 25533
    assert sum(sum(row["certified_cells"].values()) for row in alt["middle"]) == alt["middle_rectangles"]
    assert F(low_cost) == F(ledger["through_75"]["total"]) < MARK
    cost = F(pos["constant"]) + F(1, 2000)
    scaled = MARK
    for k, name in enumerate(("first", "pair", "triple")):
        scaled *= (DEGREE-k) / F("4.1")
        cost += F(pos[name]) * scaled
    assert cost == F(alt["graph_ledger_including_product"]) == F(ledger["at_76"]["total"])
    assert MARK - cost == F(alt["graph_slack"]) == F(ledger["at_76"]["slack"]) > 0
    return dict(covered_degrees=[0,DEGREE], degree_76_singleton_counts=sorted(covered),
                degree_76_cost=str(cost), degree_76_slack=str(MARK-cost),
                degree_76_intermediate_positive_triples=triples,
                zero_singleton_widths=zero["allowed_widths"], zero_count_triples=zero["count_triples"],
                zero_chord_intervals=[zero["certified_intervals"], zero_alt["intervals"]],
                zero_supporting_plane_leaves=planes["leaves"], uniform_filling_law=True)


def coverage():
    limits = old_limits()
    prices = check_graph_prices()
    shift_cost = common_shift()
    product = load("Cap77ProductIndependent")
    assert (product["palette"], product["maximum_degree"], product["allowed_singletons"]) == (40, 76, 0)
    assert product["all_overlaps"]
    product_cost = F(product["graph_cost"])
    assert MARK - product_cost == F(product["remaining_allowance"])

    # b counts distinct singleton colours, m counts singleton rows with multiplicity.
    # Removing other forced-only rows can only improve the degree upper bound d - m + b.
    by_degree = defaultdict(list)
    raw = Counter()
    for d in range(DEGREE + 1):
        for m in range(d + 1):
            for b in (range(1, min(m, PALETTE) + 1) if m else [0]):
                if m == 0:
                    raw["zero singleton"] += 1
                elif d <= limits[m]:
                    raw["old price before reduction"] += 1
                elif d - m + b <= limits[b]:
                    raw["old price after reduction"] += 1
                else:
                    raw["further incidence or width test needed for product price"] += 1
                    if b == m:
                        by_degree[d].append(b)
    expected = {72: list(range(15, 21)), 73: list(range(14, 22)),
                74: list(range(13, 23)), 75: list(range(11, 23)), 76: list(range(10, 23))}
    assert dict(by_degree) == expected
    assert sum(raw.values()) == sum(1 + sum(min(m, PALETTE) for m in range(1, d + 1))
                                     for d in range(DEGREE + 1))
    # Check the uniform upper bound for the price difference on every residual raw class.
    w = [0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358] + [0] * 33
    max_wider = max(F(w[s], 10**6 * s) for s in range(2, PALETTE + 1))
    excess = max(F("-.010") + F(".00412") * (m + (DEGREE - m) * max_wider)
                 for m in by_degree[DEGREE])
    allowance = MARK - product_cost
    assert F(".020328") * excess <= allowance < F(".020329") * excess
    return dict(palette=PALETTE, max_degree=DEGREE, raw_degree_m_b_counts=raw,
                total_raw_triples=sum(raw.values()), canonical_unresolved_for_product_price=by_degree,
                canonical_cells_before_width_and_incidence_tests=sum(map(len, by_degree.values())),
                graph_price_up_to_degree_75=prices[75],
                graph_price_degree_76_positive_singleton_comparison=prices[76],
                graph_price_degree_76_zero_singleton_comparison=str(product_cost),
                graph_price_tilt_with_product=str(shift_cost),
                positive_fibre_excess_bound=str(excess), sufficient_filling_fraction=".020328",
                final_common_price=final_cover(limits, prices[75]),
                source_receipt_sha256=receipts)


if __name__ == "__main__":
    print(json.dumps(coverage(), indent=2))
