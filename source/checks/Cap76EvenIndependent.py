"""Independently check the cap-76 profile cover and graph-induction constants.

Run with Python's standard library. This verifier uses a 1/1536 mean grid,
binary cuts with aspect ratio 17/11, and its own rational logarithm and
exponential enclosures. All comparisons, including those accepting a box,
are exact. It consumes no certificate or output from the other checkers.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
import json


Q = Fraction
PALETTE = 40
DEGREE = 76
ACTIVITY = Q("4.15")
MARK = Q(".187")
ROW_CHARGE = Q(".551314")
CONSTANT, PAIR, TRIPLE = map(Q, [".067", ".001025", ".0000545"])
TIME = tuple(map(Q, ["2.20405", "2.4", "2.6", "2.8", "3", "3.2"]))
EXP_UPPER = tuple(map(Q, ["9.0617", "11.0232", "13.4638", "16.4447", "20.0856", "24.5326"]))
SCALE = 10**6
WEIGHTS = (0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358) + (0,) * 33
MAJORANT = (1866116,) + WEIGHTS[1:]
MEAN_GRID = 1536


def exp_interval(t):
    """Sum through term 17, then bound the tail from term 18 geometrically."""
    term = total = Q(1)
    for j in range(1, 18):
        term *= t / j
        total += term
    return total, total + term * t / 18 / (1 - t / 19)


def log_ratio_upper(size):
    """Upper bound for log(s/(s-1)) from the positive atanh series."""
    y = Q(1, 2 * size - 1)
    partial = sum((y ** (2 * k + 1) / (2 * k + 1) for k in range(10)), Q(0))
    return 2 * (partial + y**21 / (21 * (1 - y * y)))


def verify_row_bounds():
    assert len(WEIGHTS) == PALETTE + 1
    assert all(0 <= a <= b for a, b in zip(WEIGHTS, MAJORANT))
    assert all(MAJORANT[j] >= MAJORANT[j + 1] for j in range(PALETTE))
    assert all(MAJORANT[j] - 2 * MAJORANT[j + 1] + MAJORANT[j + 2] >= 0
               for j in range(PALETTE - 1))
    for t, exp_upper in zip(TIME, EXP_UPPER):
        assert 0 <= t < 19 and exp_interval(t)[1] < exp_upper
    for size in range(1, PALETTE + 1):
        w = Q(WEIGHTS[size], SCALE)
        r = Q(1, size)
        u = w * r
        assert 1 <= 40 * r - 39 * u
        assert r <= Q("14.66") / 75 + 7 * u
        assert r <= Q("12.26") / 75 + Q("11.1") * u
        assert u <= Q(".134") * r + Q(".866") * (size == 1)
        for t in TIME:
            charge = t if size == 1 else size * size * log_ratio_upper(size) - size
            assert charge <= ROW_CHARGE + (t - ROW_CHARGE) * w


@lru_cache(maxsize=None)
def binomial_majorant(tick):
    denominator = PALETTE * MEAN_GRID
    numerator = sum(coef * comb(PALETTE, k) * tick**k * (denominator - tick) ** (PALETTE - k)
                    for k, coef in enumerate(MAJORANT) if coef)
    return Q(numerator, SCALE * denominator**PALETTE)


def leaf_kind(u_lo, u_hi, r_lo, r_hi):
    if (r_hi < u_lo or r_lo > Q("14.66") + 7 * u_hi
            or r_lo > Q("12.26") + Q("11.1") * u_hi):
        return "outside"

    pair_floor = u_lo * max(0, r_lo - 1)
    payment = CONSTANT + PAIR * pair_floor + TRIPLE * pair_floor * max(0, r_lo - 2)
    if payment >= 1:
        return "unit"

    # For m singleton rows, their union uses at most m labels. When m <= 40,
    # each nonsingleton can hit at most 40-m labels in the chosen spared set.
    # The m > 40 case has a separate unit payment checked below.
    m_floor = max(0, (u_lo - Q(".134") * r_hi) / Q(".866"))
    degree = min(75, 40 * r_hi - 39 * u_lo)
    effective = u_hi + max(0, 40 - m_floor) * max(0, r_hi - m_floor)

    def is_paid(bound):
        means = [((1 + t) * PALETTE - bound - ROW_CHARGE * r_hi - (t - ROW_CHARGE) * u_hi)
                 / upper for t, upper in zip(TIME, EXP_UPPER)]
        mean = max(0, *means)
        tick = min(10 * MEAN_GRID, int(MEAN_GRID * mean))
        return binomial_majorant(tick) <= payment

    if is_paid(degree):
        return "ordinary"
    if effective < degree and is_paid(effective):
        return "singletons"
    return None


def verify_cover():
    pending = [(Q(0), Q(75), Q(0), Q(75), 0)]
    counts = Counter()
    deepest = 0
    while pending:
        u_lo, u_hi, r_lo, r_hi, depth = pending.pop()
        kind = leaf_kind(u_lo, u_hi, r_lo, r_hi)
        if kind is not None:
            counts[kind] += 1
            deepest = max(deepest, depth)
            continue
        assert depth < 45, (u_lo, u_hi, r_lo, r_hi)
        if 17 * (u_hi - u_lo) > 11 * (r_hi - r_lo):
            mid = (u_lo + u_hi) / 2
            pending.extend([(u_lo, mid, r_lo, r_hi, depth + 1),
                            (mid, u_hi, r_lo, r_hi, depth + 1)])
        else:
            mid = (r_lo + r_hi) / 2
            pending.extend([(u_lo, u_hi, r_lo, mid, depth + 1),
                            (u_lo, u_hi, mid, r_hi, depth + 1)])
    return {"grid_denominator": MEAN_GRID, "split_aspect_ratio": "17/11",
            "leaf_counts": dict(sorted(counts.items())), "total_leaves": sum(counts.values()),
            "maximum_depth": deepest}


def decimal_bound(value, upwards=False):
    """Return an outward-rounded twelve-place decimal of the positive rational."""
    scale = 10**12
    integer = -((-value * scale).__floor__()) if upwards else (value * scale).__floor__()
    whole, remainder = divmod(integer, scale)
    return f"{whole}.{remainder:012d}"


def induction_constants():
    subfull = DEGREE - 1
    moment = (CONSTANT + PAIR * subfull * (subfull - 1) * MARK / ACTIVITY**2
              + TRIPLE * subfull * (subfull - 1) * (subfull - 2) * MARK / ACTIVITY**3)
    t = TIME[0]
    exp_lo, exp_hi = exp_interval(t)

    def numerator(d):
        return (1 + t) * PALETTE - d - d / ACTIVITY * (ROW_CHARGE + (t - ROW_CHARGE) * MARK)

    assert CONSTANT + PAIR * 40 * 39 > 1
    assert moment < MARK
    assert numerator(subfull) / exp_hi > ACTIVITY
    assert numerator(DEGREE) / exp_hi > 0
    assert numerator(DEGREE) / exp_lo < ACTIVITY
    return {"moment_upper": str(moment), "moment_decimal_upper": decimal_bound(moment, True),
            "degree_75_growth_lower": decimal_bound(numerator(subfull) / exp_hi),
            "degree_76_growth_lower": decimal_bound(numerator(DEGREE) / exp_hi),
            "degree_76_growth_upper": decimal_bound(numerator(DEGREE) / exp_lo, True),
            "same_scalar_growth_below_activity_at_degree_76": True}


def main():
    verify_row_bounds()
    print(json.dumps({"palette": PALETTE, "degree_cap": DEGREE, "activity": str(ACTIVITY),
                      "mark_budget": str(MARK), "row_sizes_checked": PALETTE,
                      "tangent_times_checked": len(TIME), "cover": verify_cover(),
                      "induction": induction_constants()}, indent=2))


if __name__ == "__main__":
    main()
