"""Independent audit of the cap-77 positive-singleton payment at local degree 76."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
import argparse
import json
import math

import networkx as nx
import numpy as np

from Cap77NarrowIndependent import SHARE, WS, ceiling, cut, direct, mass, pay, rowlog
from Cap77NarrowTiltIndependent import HI, LO, floor_mean, loss, verify_cell

BASE = F('.07575')
FIRST = F('.00368919')
GRID = 10**7
GRAPH_CASES = {(16, 24, h) for h in range(3, 8)} | {(17, 23, h) for h in range(2, 8)} | {
    (18, 22, h) for h in range(3, 6)}


@cache
def connected_signatures(h):
    # Project each binary row onto the eligible colours. A connected projection
    # consists of a spanning tree together with repeated edges and singletons.
    signatures = set()
    if h == 0:
        return signatures
    signatures.add(((h, 0, h),))
    for n in range(2, h + 2):
        choices = [(a, b) for b in range(n) for a in range(b + 1)]
        extra = h - (n - 1)
        for spanning in nx.nonisomorphic_trees(n):
            tree = list(spanning.edges)
            for additions in combinations_with_replacement(choices, extra):
                adj = [set() for _ in range(n)]
                degree = [0] * n
                for a, b in (*tree, *additions):
                    degree[a] += 1
                    if a != b:
                        degree[b] += 1
                        adj[a].add(b)
                        adj[b].add(a)
                signature = tuple(sorted((degree[a], len(adj[a]), degree[a] + sum(degree[b] for b in adj[a]))
                                         for a in range(n)))
                signatures.add(signature)
    return signatures


@cache
def nonempty_signatures(h):
    if not h:
        return {()}
    signatures = set(connected_signatures(h))
    for k in range(1, h // 2 + 1):
        # A disconnected graph has some component using at most half the rows.
        for first, rest in product(connected_signatures(k), nonempty_signatures(h - k)):
            signatures.add(tuple(sorted(first + rest)))
    return signatures


@cache
def projections(h):
    result = set()
    for used in range(h + 1):
        for state in nonempty_signatures(used):
            total = sum(t for t, _, _ in state)
            groups = Counter((t, peers, total - star) for t, peers, star in state)
            result.add((total, tuple(sorted(groups.items()))))
    return tuple(sorted(result, reverse=True))


def digest(signatures):
    return sha256(json.dumps(sorted(signatures), separators=(',', ':')).encode()).hexdigest()


def shape_control():
    # A marked colour and three other eligible colours see repeated, forced,
    # empty and singly projected rows. Check all four-row multisets directly.
    masks = [0] + [1 << i for i in range(4)] + [(1 << i) | (1 << j) for i in range(4) for j in range(i)]
    universe = set(projections(4))
    cases = 0
    for rows in combinations_with_replacement(masks, 4):
        sig = []
        total = sum(row.bit_count() for row in rows)
        for c in range(4):
            incident = [row for row in rows if row & (1 << c)]
            if not incident:
                continue
            banned = 1 << c
            for row in incident:
                banned |= row
            leftover = sum((row & ~banned).bit_count() for row in rows)
            sig.append((len(incident), banned.bit_count() - 1, leftover))
        assert (total, tuple(sorted(Counter(sig).items()))) in universe
        cases += 1
    return cases


def conditional_controls():
    labels = set(range(5))
    binary = [set(s) for s in combinations(labels, 2)]
    broad = [set(s) for k in (3, 4, 5) for s in combinations(labels, k)]
    cases = 0
    for ix in combinations_with_replacement(range(len(binary)), 3):
        rows = [binary[i] for i in ix]
        for wide in broad:
            for forced in ({0}, {0, 1}):
                eligible = labels - forced
                for c in eligible:
                    other = set().union(*(row-{c} for row in rows if c in row)) - forced
                    tracked = eligible - other - {c}
                    j = len(tracked)
                    if not j:
                        continue
                    removed = [row-{c} for row in (*rows, wide)]
                    inc = sum(len(row & tracked) for row in rows)
                    pmiss = [prod(F(len(row-{t}), len(row)) for row in removed) for t in tracked]
                    bound = F(1, 2**inc)*F(len(wide)-2, len(wide)-1)**min(j, len(wide)-1)
                    assert prod(pmiss) >= bound
                    # Recover the exact share from the conditional words and compare it to
                    # the independent-binomial expression at the true tracked arithmetic mean.
                    outcomes = Counter(len(eligible-{c}-set(word)) for word in product(*removed))
                    actual = sum(v*SHARE[t] for t, v in outcomes.items())/sum(outcomes.values())
                    probability = sum(pmiss)/j
                    majorant = sum(SHARE[i]*comb(j,i)*probability**i*(1-probability)**(j-i) for i in range(j+1))
                    assert actual <= majorant
                    cases += 1
    # With one residual binary row {a,b}, both tracked labels are missed with
    # separate probabilities 1/2. Charging one incidence instead of two fails.
    assert F(1, 4) < F(1, 2)
    return dict(conditional_erasure_events=cases, one_endpoint_false_lower_bound='1/2', actual_product='1/4')


def exact_profile(q, singletons, distinct, h, triples, full_palette):
    forced = set(range(distinct)); eligible = set(range(distinct, q))
    special = sorted(eligible)[:5]; tail = eligible - set(special)
    low, a, b, c, d = special
    patterns = [{0,1}, {0,low}, {a,b}, {1,c}, {b,d}, {d,low}, {a,b}]
    rows = [{i % distinct} for i in range(singletons)] + [patterns[i%7] for i in range(h)]
    rows += [[{0,low,b}, {a,c,d}, {1,b,d}, {low,a,c}][i%4] for i in range(triples)]
    rows += [set(range(q)) if full_palette else eligible] * (76-len(rows))
    assert len(rows) == 76
    if full_palette:
        assert set.union(*rows) == set(range(q))
    hist = Counter(tuple(sorted(row)) for row in rows)
    # Collapse only indistinguishable eligible columns. The 2^5 special subsets
    # retain every binary overlap and the large rows can also contain forced labels.
    moments = [F(0)]*(len(eligible)+1)
    for t in range(len(special)+1):
        for marked in combinations(special,t):
            C = set(marked)
            for r in range(len(tail)+1):
                p = F(comb(len(tail),r))
                for key, v in hist.items():
                    row = set(key)
                    assert not (row & tail) or tail <= row
                    taken = len(C & row) + (r if tail <= row else 0)
                    p *= F(len(row)-taken,len(row))**v
                moments[t+r] += p
    probabilities = [sum((-1)**(j-i)*comb(j,i)*moments[j] for j in range(i,len(moments)))
                     for i in range(len(moments))]
    assert sum(probabilities)==1 and min(probabilities)>=0
    actual = sum(WS[i]*p for i,p in enumerate(probabilities))
    x = [F(1,len(row)) for row in rows]; y = [WS[len(row)]/len(row) for row in rows]
    s = sum(x); sq = sum(t*t for t in x)
    pair = sum(b*(s-a) for a,b in zip(x,y))
    triple = sum(b*((s-a)**2-sq+a*a) for a,b in zip(x,y))
    price = BASE + FIRST*sum(y) + F(1237,10**6)*pair + F(4,10**6)*triple
    assert actual <= price
    return dict(m=singletons, forced=distinct, binary=h, ternary=triples, remaining_full_palette=full_palette,
                exact_mark=str(actual), price=str(price), mark_rounded=float(actual), slack_rounded=float(price-actual))


@cache
def rows_array(n, h):
    # All arrays contain one column per eligible colour. Recheck that there
    # are enough labels even in the most dispersed projected multigraph.
    signatures = projections(h)
    total = np.array([s for s, _ in signatures], dtype=np.int64)
    t, peers, outside = [np.empty((len(signatures), n), dtype=np.int64) for _ in range(3)]
    for ix, (s, groups) in enumerate(signatures):
        cur = 0
        for (degree, neighbours, other), mult in groups:
            t[ix, cur:cur+mult] = degree
            peers[ix, cur:cur+mult] = neighbours
            outside[ix, cur:cur+mult] = other
            cur += mult
        assert cur <= n
        t[ix, cur:], peers[ix, cur:], outside[ix, cur:] = 0, 0, s
    return total, t, peers, outside


def prefix_limit(n, j, mass_cap, geometric_floor):
    # The grid-scaled head mass satisfies both AM-GM inequalities. The
    # polynomial is decreasing past the equal-means point j*mass_cap/n.
    left = (j * mass_cap + n - 1) // n
    right = mass_cap
    goal = geometric_floor**n * j**j * (n-j)**(n-j)
    lead = n**n
    while left < right:
        mid = (left + right) // 2
        if lead * mid**j * (mass_cap-mid)**(n-j) <= goal:
            right = mid
        else:
            left = mid + 1
    return left


def dual_certificate(groups, n, aa, gg, price):
    """Float water filling proposes integer dual tangents. Only the final integer tests accept."""
    # Each row is (upper share, multiplicity, lower group mass, upper group mass), in grid units.
    if sum(l for b, v, l, u in groups) > aa:
        return True
    if sum(b*u for b, v, l, u in groups) <= price:
        return True
    b = [x[0]/GRID for x in groups]
    mult = [x[1] for x in groups]
    lo = [max(1e-14, x[2]/(x[1]*GRID)) for x in groups]
    hi = [x[3]/(x[1]*GRID) for x in groups]
    a = aa / GRID
    if gg <= 0 or any(v > w for v, w in zip(lo, hi)):
        return False
    goal = n*math.log(gg/(GRID*n))

    def solve(mu):
        def at(lam):
            return [u if bj >= lam else min(u, max(l, mu/(lam-bj))) for bj, l, u in zip(b, lo, hi)]
        bottom, top = 0., max(b) + 1 + mu*n/max(a, 1e-10)
        while sum(v*x for v, x in zip(mult, at(top))) > a + 1e-13 and top < 1e13:
            top *= 2.
        for _ in range(35):
            mid = (bottom + top)/2
            if sum(v*x for v, x in zip(mult, at(mid))) > a:
                bottom = mid
            else:
                top = mid
        x = at(top)
        return top, x, sum(v*math.log(y) for v, y in zip(mult, x))

    def verified(mu, lam, values):
        ll = max(0, round(lam*GRID))
        es = [max(1, round(mu/x*GRID)) for x in values]
        total = ll * aa
        power = gg**n
        for (b, v, l, u), e in zip(groups, es):
            slope = b - ll + e
            total += max(slope*l, slope*u)
            power *= e**v
        return total <= price or (total-price)**n <= power

    left, right = 0.0, .002
    for _ in range(18):
        lam, values, logprod = solve(right)
        if verified(right, lam, values):
            return True
        if logprod >= goal:
            break
        left, right = right, 2*right
    for _ in range(25):
        mid = (left+right)/2
        lam, values, logprod = solve(mid)
        if verified(mid, lam, values):
            return True
        if logprod < goal:
            left = mid
        else:
            right = mid
    return False


def graph_cell(m, n, N, h, x, X, y, Y):
    if h < 1 or h > 9 or n < 2*h:
        return False
    z = pay(m, x+F(h, 2), X+F(h, 2), y+h*WS[2]/2, h, BASE, FIRST)
    aa = ceiling(GRID * cut(n, z))
    price = int(z * GRID**2)
    large = [loss(j, N, False, X, Y) for j in range(n+1)]
    erased = [loss(j, N, True, X, Y) for j in range(n+1)]
    logtwo = rowlog(2)

    @cache
    def geom(j, inc):
        return int(GRID * floor_mean(j, large[j] + inc * logtwo)) if j else 0

    S, ts, ps, os = rows_array(n, h)
    needed = np.array([mass(n, large[n]+v*logtwo) > z for v in range(2*h+1)], dtype=bool)
    ix = np.flatnonzero(needed[S])
    if not ix.size:
        return 'projected_original'
    S, ts, ps, os = S[ix], ts[ix], ps[ix], os[ix]
    shares = np.zeros((h+1, 2*h+1), dtype=np.int64)
    for degree, outside in set(zip(ps.ravel().tolist(), os.ravel().tolist())):
        j = n-1-degree
        shares[degree, outside] = ceiling(GRID*mass(j, erased[j]+outside*logtwo, True)) if j else GRID
    bn = shares[ps, os]
    order = np.argsort(-bn, axis=1)
    bn = np.take_along_axis(bn, order, axis=1)
    degree = np.take_along_axis(ts, order, axis=1)
    inc = np.cumsum(degree, axis=1)
    caps = np.array([ceiling(F(GRID, 2**t)) for t in range(h+1)], dtype=np.int64)
    hi = np.cumsum(caps[degree], axis=1)
    # For q=40 every product below is bounded by GRID^2 * 40, below 2^63.
    result = bn[:, -1] * aa
    floors = {int(s): geom(n, int(s)) for s in set(S)}
    for j in range(1, n):
        gaps = bn[:, j-1] - bn[:, j]
        if not np.any(gaps):
            continue
        side = S-inc[:, j-1]
        G = np.array([geom(n-j, c) for c in range(2*h+1)], dtype=np.int64)
        H = np.zeros(2*h+1, dtype=np.int64)
        for s, g in floors.items():
            H[s] = prefix_limit(n, j, aa, g)
        result += gaps * np.minimum(np.minimum(hi[:, j-1], aa - G[side]), H[S])
    remaining = np.flatnonzero(result > price)
    for ix in remaining:
        groups = Counter(zip(bn[ix].tolist(), degree[ix].tolist()))
        arr = [(b, v, geom(v, v*t), v*int(caps[t])) for (b, t), v in groups.items()]
        if not dual_certificate(arr, n, aa, floors[int(S[ix])], price):
            return False
    return 'projected_dual' if remaining.size else 'projected_prefix'


def cover_count(m, only=None):
    totals, cells, graph_counts = Counter(), Counter(), Counter()
    maximum = 0
    for b in range(1, m+1):
        n = 40 - b
        for h in range(77-m):
            if only and (n, h) != tuple(only):
                continue
            N = 76-m-h
            tasks = [(F(N, 40), F(N, 3), F(0), WS[3]*N/3, 0)]
            while tasks:
                x, X, y, Y, depth = tasks.pop()
                maximum = max(maximum, depth)
                y = max(y, *(a*x+c*N for a, c in LO))
                Y = min(Y, *(a*X+c*N for a, c in HI))
                if y > Y:
                    cells['empty'] += 1
                    continue
                leaf = verify_cell(m, n, N, h, x, X, y, Y, BASE, FIRST)
                if leaf:
                    cells[leaf] += 1
                    continue
                if (m, n, h) in GRAPH_CASES and depth >= 5:
                    certified = graph_cell(m, n, N, h, x, X, y, Y)
                    if certified:
                        cells[certified] += 1
                        graph_counts[h] += 1
                        continue
                if depth >= 40:
                    raise ValueError((m, n, h, x, X, y, Y))
                if X-x > 4*(Y-y):
                    mid = (x+2*X)/3
                    tasks.extend(((x, mid, y, Y, depth+1), (mid, X, y, Y, depth+1)))
                else:
                    mid = (2*y+Y)/3
                    tasks.extend(((x, X, y, mid, depth+1), (x, X, mid, Y, depth+1)))
            totals[n] += 1
    return dict(m=m, eligible_colours_and_binary_counts=dict(sorted(totals.items())),
                certified_cells=dict(cells), projected_leaves_by_binary_count=dict(graph_counts), maximum_depth=maximum)


def full_report():
    assert BASE+3*FIRST > F('.0845')
    low = [direct(m, 76, BASE, FIRST) for m in (1, 2)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        middle = list(pool.map(cover_count, range(10, 23)))
    kinds = Counter()
    domains = 0
    for item in middle:
        m = item['m']
        assert item['eligible_colours_and_binary_counts'] == dict.fromkeys(range(40-m, 40), 77-m)
        domains += m*(77-m)
        kinds.update(item['certified_cells'])
    activity, mark = F('4.1'), F('.15635')
    d = 76
    price = (BASE + FIRST*d*mark/activity + F(1237,10**6)*d*(d-1)*mark/activity**2
             + F(4,10**6)*d*(d-1)*(d-2)*mark/activity**3 + F(1,2000))
    assert price < mark
    return dict(degree=d, palette=40, positive_constant=str(BASE), positive_first=str(FIRST),
                ordered_pair='1237/1000000', ordered_triple='1/250000',
                inherited_earlier_price='3..9 and 23..76', low=low, middle=middle,
                distinct_forced_and_binary_domains=domains, middle_leaf_totals=dict(kinds),
                middle_rectangles=sum(kinds.values()), graph_ledger_including_product=str(price),
                graph_slack=str(mark-price))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shapes', type=int, default=9)
    parser.add_argument('--middle', type=int, nargs='+')
    parser.add_argument('--only', type=int, nargs=2)
    parser.add_argument('--low', action='store_true')
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--compare-primary-shapes', action='store_true')
    args = parser.parse_args()
    if args.all:
        print(json.dumps(full_report(), indent=2))
    elif args.compare_primary_shapes:
        from Cap77NarrowBinaryShapes import shapes
        output = {}
        for h in range(args.shapes+1):
            own, primary = projections(h), shapes(h)
            assert own == primary
            output[h] = dict(signature_count=len(own), common_sha256=digest(own))
        print(json.dumps(output,indent=2))
    elif args.middle:
        for m in args.middle:
            print(json.dumps(cover_count(m, args.only)), flush=True)
    elif args.controls:
        profiles=[(16,16,7,4,False), (17,17,7,2,False), (18,18,4,3,False),
                  (17,16,7,2,True), (17,16,59,0,False), (1,1,0,0,True), (27,27,0,0,False)]
        rect = [F(t) for t in ('19981/3240', '42241/5832', '3138607/22781250', '34524677/91125000')]
        assert verify_cell(16,24,53,7,*rect,BASE,FIRST) is None
        assert graph_cell(16,24,53,7,*rect) == 'projected_dual'
        ell, f = F('4.1'), F('.15635')
        raised = (BASE+F('.00368920')*76*f/ell+F('.001237')*76*75*f/ell**2
                  + F('.000004')*76*75*74*f/ell**3+F(1,2000))
        assert raised > f
        print(json.dumps(dict(erasure=conditional_controls(), degree_76=[exact_profile(40,*p) for p in profiles],
            dual_rectangle=dict(m=16,n=24,h=7,box=list(map(str,rect)),tilt='unpaid',independent_result='projected_dual'),
            rounded_coefficient_control=dict(first='.00368920',ledger=str(raised),excess=str(raised-f))),indent=2))
    elif args.low:
        print(json.dumps([direct(m, 76, BASE, FIRST) for m in (1, 2)]))
    else:
        print(json.dumps(dict(algorithm='ordinary spanning tree plus extra projected rows and disjoint union',
                              finite_small_control=shape_control(),
                              by_binary_count={h: dict(count=len(projections(h)), sha256=digest(projections(h)))
                                               for h in range(args.shapes + 1)}), indent=2))
