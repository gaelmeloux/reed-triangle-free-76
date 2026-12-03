"""Replay rational supporting planes on all zero-singleton width distributions.

The binary subdivision is deterministic. Each leaf supplies two affine slopes and
a tangent point for the exponential. The verifier does not trust the LP used to
find the planes. It checks each plane against every integer width.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
import gzip
import json


DEGREE = 76
WIDTHS = range(2, 41)
MARKS = (0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358)
SCALE = 10**12
HERE = Path(__file__).resolve().parent


@cache
def log_bounds(value):
    """Atanh series with a geometric upper tail, after reduction to [1,2]."""
    if value < 1:
        low, high = log_bounds(1 / value)
        return -high, -low
    if value > 2:
        low, high = log_bounds(value / 2)
        low2, high2 = log_bounds(Q(2))
        return low + low2, high + high2
    t = (value - 1) / (value + 1)
    lower = 2 * sum(t**(2*k+1) / (2*k+1) for k in range(15))
    return lower, lower + 2*t**31 / (1-t*t)


def down(x):
    return Q((x * SCALE).__floor__(), SCALE)


def up(x):
    return -down(-x)


@cache
def rounded_log(x):
    low, high = log_bounds(x)
    return down(low), up(high)


X = {s: Q(1, s) for s in WIDTHS}
Y = {s: Q(MARKS[s] if s < len(MARKS) else 0, 10**6*s) for s in WIDTHS}
C = {s: tuple(s*k for k in rounded_log(Q(s, s-1))) for s in WIDTHS}
L = {s: rounded_log(1 + 2*X[s])[0] for s in WIDTHS}
NORM_HIGH = rounded_log(Q(61, 41))[1]


@cache
def binomial_upper(loss, trials):
    # The proved fifth Taylor lower bound at -loss/10240 is positive on this domain.
    power = total = Q(1)
    for i in range(1, 6):
        power *= -loss / (10240*i)
        total += power
    assert total > 0
    p = down(40 * down(total**256) / trials)
    assert 0 <= p <= 1
    phi = (1866116, *MARKS[1:])
    return up(sum(Q(v, 10**6)*comb(trials, j)*p**j*(1-p)**(trials-j)
                  for j, v in enumerate(phi)))


def lower_bound(box, plane, rate, constant, max_four, trials):
    rl, rh, cl, ch = box
    alpha, beta = (Q(k, 10**8) for k in plane[:2])
    theta = Q(plane[2], 10**6)
    assert theta >= 0
    tangent = Q(0)
    if theta:
        tangent = theta*(1-DEGREE*NORM_HIGH-rounded_log(theta)[1])/2000
    rows = {}
    for s in WIDTHS:
        x = X[s]
        # For a price marked at row i, exclude i from the second reciprocal sum.
        other_squared = (rl-x)**2 - rh/2 + x*x
        payment = Y[s]*(rate + Q(".001237")*(rl-x) + Q(".000004")*other_squared)
        rows[s] = (payment + theta*L[s]/2000 - alpha*x
                   - max(beta*C[s][0], beta*C[s][1]))
    intercept = min(v for s, v in rows.items() if s != 4)
    width_four_loss = max_four * min(0, rows[4] - intercept)
    return (constant + tangent + min(alpha*rl, alpha*rh) + min(beta*cl, beta*ch)
            + DEGREE*intercept + width_four_loss - binomial_upper(ch, trials))


def split(box):
    rl, rh, cl, ch = box
    if 3*(ch-cl) > rh-rl:
        mid = (cl+ch)/2
        return (rl,rh,cl,mid), (rl,rh,mid,ch)
    mid = (rl+rh)/2
    return (rl,mid,cl,ch), (mid,rh,cl,ch)


def verify_case(label, table, max_four, constant, rate, trials):
    leaves = iter(table)
    first = next(leaves)
    current = first
    max_depth = 0
    min_slack = None
    boxes_done = 0

    def visit(box, depth):
        nonlocal current, max_depth, min_slack, boxes_done
        assert current is not None and depth <= current[0] <= 50
        if depth < current[0]:
            left, right = split(box)
            visit(left, depth+1)
            visit(right, depth+1)
            return
        value = lower_bound(box, current[1:], Q(rate), Q(constant), max_four, trials)
        assert value >= 0, (label, box, value)
        boxes_done += 1
        min_slack = value if min_slack is None else min(min_slack, value)
        max_depth = max(max_depth, depth)
        current = next(leaves, None)

    visit((Q(19,10), Q(38), Q(76), Q(106)), 0)
    assert current is None and boxes_done == len(table)
    return dict(constant=constant, first=rate, maximum_four=max_four, trials=trials,
                leaves=boxes_done, depth=max_depth, minimum_box_slack=str(min_slack))


def main():
    with gzip.open(HERE / "Cap77WidthPlanesData.json.gz", "rt") as handle:
        tables = json.load(handle)
    cases = {
        "one_retained": (76, ".07575", ".00368919", 39),
        "four_retained": (76, ".0745", ".00412", 36),
        "at_most_twelve_fours": (12, ".0745", ".00412", 40),
        "ordinary_excess_0013": (76, ".0758", ".00412", 40),
    }
    assert set(tables) == set(cases)
    return {k: verify_case(k, tables[k], *params) for k, params in cases.items()}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))

