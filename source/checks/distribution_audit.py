"""Independent rational checks of the marked-colouring induction and its sampling laws."""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod


def require(statement):
    if not statement:
        raise ArithmeticError("distribution audit failed")


def exp_bounds(z, n=24):
    """A Taylor lower bound and a geometric upper bound for exp(z), z >= 0."""
    require(0 <= z < n + 2)
    partial = term = F(1)
    for j in range(1, n + 1):
        term *= z / j
        partial += term
    return partial, partial + term * z / (n + 1) / (1 - z / (n + 2))


def h_upper(s, n=12):
    """Bound s² log(s/(s-1)) - s using its power series in 1/s."""
    return sum(F(1, (j + 2) * s**j) for j in range(n)) + F(s, (s - 1) * (n + 2) * s**n)


def dec_bound(y, upward):
    scale = 10**8
    v = y * scale
    a = v.numerator // v.denominator
    a += int(upward and F(a) < v)
    return f"{a // scale}.{a % scale:08d}"


def exact_arithmetic():
    x, rho, ell = F(1, 3), F(1, 15), F(5)
    tg, tm = F(13, 6), F(19, 8)
    g, a, m = F(14, 25), F(173, 5000), F(159, 1000)
    f = rho / x
    em_lo, em_hi = exp_bounds(tm)
    k_lo, k_hi = (1 - x) / em_hi, (1 - x) / em_lo
    for s in range(1, 8):
        hg, hm = (tg, tm) if s == 1 else (h_upper(s), h_upper(s))
        require(hg <= g + (tg - g) * x**(s - 1))
        require(s * (exp_bounds(k_hi * hm / s)[1] - 1) <= a + (m - a) * x**(s - 1))
    # For all s >= 8, h(s) <= 1/2 + 1/[3(s-1)].  The upper bound on
    # s(exp(w/s)-1) is w/(1-w/s), using exp(y) <= 1/(1-y) for 0 <= y < 1.
    tail = F(1, 2) + F(1, 21)
    w = k_hi * tail
    require(tail < g and w < 8 and w / (1 - w / 8) < a)
    slope_cost = 1 + (g + (tg - g) * f) / ell
    require((1 + tg) - 2 * slope_cost > 0)
    require((1 + m / ell)**2 < 1 + k_lo * (tm - 1))
    eg_hi = exp_bounds(tg)[1]

    def growth_lower(q, d):
        num = (1 + tg) * q - d * slope_cost
        require(num > 0)
        return num / eg_hi

    def transform_upper(q, d):
        z = k_lo * ((1 + tm) * q - d)
        return ((1 - f) * (1 + a / ell)**d + f * (1 + m / ell)**d) / exp_bounds(z)[0]

    out = {}
    for q, cap in [(48, 93), (47, 90)]:
        low, full, transform = growth_lower(q, cap - 1), growth_lower(q, cap), transform_upper(q, cap - 1)
        require(low > ell and full > 0 and transform < rho)
        out[str(cap)] = dict(growth_below_cap_lower=dec_bound(low, False),
                             full_degree_growth_lower=dec_bound(full, False),
                             transform_below_cap_upper=dec_bound(transform, True))
    return out


def coupon_tests():
    # Symbol 0 blocks no colour.  Its presence models unmatched correspondence colours.
    # A row is a nonempty set of outcomes in {0,...,q}. Check every multiset of d <= 4
    # rows for q <= 3 and all ordinary nonempty lists at q=4.
    result = {}
    for q in range(1, 5):
        # Zero is represented by a separate list bit, not a bit used by a colour.
        masks = range(1, 1 << (q + int(q <= 3)))
        cases = 0
        for d in range(5):
            for rows in combinations_with_replacement(masks, d):
                used = Counter({0: 1})
                for row in rows:
                    nxt = Counter()
                    for z, n in used.items():
                        for c in range(q + int(q <= 3)):
                            if row >> c & 1:
                                nxt[z | ((1 << c) if c < q else 0)] += n
                    used = nxt
                count = prod(row.bit_count() for row in rows)
                avoid = [prod(row.bit_count() - (row >> c & 1) for row in rows) for c in range(q)]
                require(sum(used.values()) == count)
                require(sum(n * 3**z.bit_count() for z, n in used.items()) * count**(q - 1)
                        <= prod(3 * count - 2 * number for number in avoid))
                cases += 1
        result[str(q)] = cases
    return result


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def marked_measure_tests():
    # Labelled simple triangle-free graphs of orders 1..4, q in {2,3}. All centres,
    # neighbour subsets and choices of at most one mark. Zero lists contribute exactly
    # zero to the weighted exterior, but do occur in the enlarged deletion measure.
    result = Counter()
    x = F(1, 3)
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for word in range(1 << len(edges)):
            nb = [0] * n
            for j, (a, b) in enumerate(edges):
                if word >> j & 1:
                    nb[a] |= 1 << b
                    nb[b] |= 1 << a
            if any((nb[a] >> b & 1) and nb[a] & nb[b] for a, b in edges):
                continue
            result["graphs"] += 1
            for q in (2, 3):
                memo = {}

                def states(keep):
                    if keep not in memo:
                        vertices = [i for i in range(n) if keep >> i & 1]
                        words = []
                        for colors in product(range(q), repeat=len(vertices)):
                            z = dict(zip(vertices, colors))
                            if all(z[a] != z[b] for a, b in edges if a in z and b in z and (nb[a] >> b & 1)):
                                words.append(z)
                        memo[keep] = words
                    return memo[keep]

                def sizes(T, z):
                    return {i: q - len({c for j, c in z.items() if nb[i] >> j & 1})
                            for i in range(n) if T >> i & 1}

                for v in range(n):
                    H = ((1 << n) - 1) ^ (1 << v)
                    for T in submasks(nb[v]):
                        left = [sizes(T, z) for z in states(H)]
                        right = [sizes(T, z) for z in states(H ^ T)]
                        for mark in [None] + [i for i in range(n) if T >> i & 1]:
                            def weight(s):
                                return 1 if mark is None else x**(s[mark] - 1)
                            lhs = sum(F(weight(s), prod(s.values())) for s in left)
                            rhs = sum(weight(s) for s in right if all(s.values()))
                            full = sum(weight(s) for s in right)
                            require(lhs == rhs <= full)
                            result["identities"] += 1
                            result["strict_after_dropping_indicator"] += int(lhs < full)
    require(result["strict_after_dropping_indicator"] > 0)
    return dict(result)


if __name__ == "__main__":
    print(json.dumps(dict(arithmetic=exact_arithmetic(), coupon_list_multisets=coupon_tests(),
                          marked_measure=marked_measure_tests()), indent=2))
