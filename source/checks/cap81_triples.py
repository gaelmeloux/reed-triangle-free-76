"""Exact rational cover for the cap-81 ordered-pair and ordered-triple law.

Independent of Lean. Run with ordinary Python 3. The cover adapts its splitting
axis to the immediately resolvable children. Bernstein values use 42 trials.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
import json

QCOLOURS = 42
G = Q(".551314")
L = Q("4.3")
F = Q(".1738")
B, C, K = map(Q, (".06125", ".0009", ".000054"))
W = tuple(map(Q, ("0", "1", ".133884", ".059219", ".031221",
                  ".016503", ".007420", ".002358")))
PHI = (2-W[2], *W[1:])
TIMES = tuple(map(Q, ("2.20405", "2.4", "2.6", "2.8", "3", "3.2")))


def exp_bounds(x):
    assert 0 <= x <= 4
    term = total = Q(1)
    for j in range(1, 29):
        term *= x / j
        total += term
    return total, total + term * x / 29 / (1 - x / 30)


def ceil4(x):
    return Q(-(-10000*x // 1), 10000)


EXP = tuple(ceil4(exp_bounds(t)[1]) for t in TIMES)


@cache
def bernstein(tick):
    p = Q(tick, 42000)
    return sum(v * comb(42, j) * p**j * (1-p)**(42-j)
               for j, v in enumerate(PHI))


@cache
def leaf(ul, uh, rl, rh):
    if rh < ul or Q("15.71")+7*uh < rl or Q("13.08")+Q("11.1")*uh < rl:
        return "outside_profile"
    pair = max(0, rl-1)*ul
    pay = B + C * pair + K * max(0, rl-2)*pair
    if pay >= 1:
        return "mark_at_most_one"
    d = min(80, 42*rh - 41*ul)
    a = max(Q(0), *(((1+t)*42-d-G*rh-(t-G)*uh)/e
                     for t, e in zip(TIMES, EXP)))
    tick = min(10000, 1000*a // 1)
    if bernstein(tick) <= pay:
        return "binomial"
    return None


def cover(box, depth=0):
    label = leaf(*box)
    if label:
        return Counter({label: 1}), depth
    assert depth < 32, box
    ul, uh, rl, rh = box
    um, rm = (ul+uh)/2, (rl+rh)/2
    axes = [[(ul, um, rl, rh), (um, uh, rl, rh)],
            [(ul, uh, rl, rm), (ul, uh, rm, rh)]]
    axis = max(range(2), key=lambda i: (
        sum(bool(leaf(*c)) for c in axes[i]),
        (uh-ul)*Q(6,5) if i == 0 else rh-rl))
    (left, ld), (right, rd) = [cover(c, depth+1) for c in axes[axis]]
    return left+right, max(ld, rd)


def main():
    for s in range(1, 43):
        w = W[s] if s < len(W) else 0
        x, y = Q(1,s), Q(w,s)
        assert 1 <= 42*x-41*y
        assert x <= Q("15.71")/80+7*y and x <= Q("13.08")/80+Q("11.1")*y
    labels, depth = cover(tuple(map(Q, (0,80,0,80))))
    t = TIMES[0]
    growth = [((1+t)*42-d - d/L*(G+(t-G)*F))/exp_bounds(t)[1] for d in (80,81)]
    moment = B + C*80*79*F/L**2 + K*80*79*78*F/L**3
    assert growth[0] > L and growth[1] > 0 and moment < F
    assert all(PHI[i] >= PHI[i+1] for i in range(7))
    # Dropping the cubic term breaks this scalar majorization on the actual
    # profile of 22 singleton and 58 full lists. This tests the deduction from
    # these six tangents, not the conditional weight for the lists themselves.
    r, u = 22+Q(58,42), Q(22)
    pair = r*u-22
    a = max(Q(0), *(((1+t)*42-80-G*r-(t-G)*u)/exp_bounds(t)[0] for t in TIMES))
    tick_hi = -(-1000*a//1)
    envelope = min(1, bernstein(tick_hi))
    assert envelope > B+C*pair
    # Independent direct law when all 22 forced colours are different.
    # Index by the number of still-missed colours, initially 20.
    counts = [0]*20 + [1]
    for _ in range(58):
        nxt = [0]*21
        for j, amount in enumerate(counts):
            nxt[j] += (42-j)*amount
            if j:
                nxt[j-1] += j*amount
        counts = nxt
    assert sum(counts) == 42**58
    actual = sum(counts[j]*weight for j, weight in enumerate(W))/42**58
    assert actual < B+C*pair
    smaller_palette = ((1+TIMES[0])*41-78-78/L*(G+(TIMES[0]-G)*F))/exp_bounds(TIMES[0])[0]
    assert smaller_palette < L
    print(json.dumps(dict(palette=42, maximum_degree=81,
        growth_activity=str(L), mark_bound=str(F),
        intercept=str(B), pair_coefficient=str(C), triple_coefficient=str(K),
        tangent_exp_upper=list(map(str,EXP)), boxes=dict(labels), depth=depth,
        subfull_growth_lower=float(growth[0]), full_growth_lower=float(growth[1]),
        moment_exact=str(moment), moment_upper=float(moment),
        remove_cubic_control=dict(singletons=22, full_lists=58, mark_floor=float(envelope),
                                  smaller_payment=float(B+C*pair), actual_mark_distinct_singletons=float(actual)),
        unchanged_growth_at_q41_d78_upper=float(smaller_palette)), indent=2))


if __name__ == "__main__":
    main()
