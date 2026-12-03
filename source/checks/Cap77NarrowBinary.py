"""Outward rational degree-76 positive-singleton cover, including binary overlaps."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
import math
import sys

from Cap77Narrow import DEN, W, below_cutoff, ceil, log_up, original, upper_mass
from Cap77NarrowBinaryShapes import shapes, states
from Cap77NarrowTilt import LO, HI, charge, geom, leaf

CONSTANT, FIRST = Q('.07575'), Q('.00368919')


@cache
def prefix_mass(n, k, a, g):
    """Upper endpoint for a top-k sum after applying AM–GM to it and its complement."""
    if k == n:
        return a
    if k == 0:
        return Q(0)
    if g >= a:
        return a*k/n
    low, high = ceil(DEN*a*k/n), ceil(DEN*a)
    product = (g/n)**n
    while low < high:
        tick = (low + high)//2
        x = Q(tick, DEN)
        value = (x/k)**k * (max(0, a-x)/(n-k))**(n-k)
        if value <= product:
            high = tick
        else:
            low = tick + 1
    return min(a, Q(low, DEN))


def dual(n, a, g, groups, price):
    """Select a multiplier using SLSQP and independently check its exact power inequality."""
    import numpy as np
    from scipy.optimize import minimize

    if sum(v*lo for b,v,t,lo,hi in groups) > a:
        return True
    if g <= 0:
        return False
    b = np.array([float(x[0]) for x in groups])
    v = np.array([x[1] for x in groups])
    lo = np.array([float(x[3]) for x in groups])
    hi = np.array([float(x[4]) for x in groups])
    af = float(a)
    start = np.minimum(hi, np.maximum(lo, np.full(len(groups), af/n)))
    with np.errstate(all='ignore'):
        optimum = minimize(lambda x: -np.dot(v, x*b), start, jac=lambda x: -v*b,
            bounds=list(zip(np.maximum(lo,1e-14),hi)),
            constraints=[dict(type='ineq', fun=lambda x: af-np.dot(v,x), jac=lambda x: -v),
                         dict(type='ineq', fun=lambda x: np.dot(v,np.log(x))-n*math.log(float(g)/n),
                              jac=lambda x: v/x)], method='SLSQP', options={'ftol':3e-10,'maxiter':30})
    if not optimum.success or -optimum.fun > float(price)+3e-7:
        return False
    denominator = 10**8
    lam = Q(max(0, round(denominator*optimum.multipliers[0])), denominator)
    mu = optimum.multipliers[1]
    total, power = lam*a, Q(1)
    for i, (b,v,t,lo,hi) in enumerate(groups):
        e = Q(max(1,round(denominator*mu/optimum.x[i])),denominator)
        coefficient = b-lam+e
        total += v*max(lo*coefficient, hi*coefficient)
        power *= e**v
    return total <= price or ((total-price)/g)**n <= power


def graph_cell(m, n, h, N, left, right, bottom, top):
    row_sum = m+left+Q(h,2)
    fees = bottom+Q(h*W[2],2*10**6)
    square_upper = Q(h,4)+right/3
    pair = m*max(0,row_sum-1)+fees*max(0,row_sum-Q(1,2))
    triple = (m*max(0,max(0,row_sum-1)**2-(m-1)-square_upper)
              +fees*max(0,max(0,row_sum-Q(1,2))**2-m-square_upper))
    price = CONSTANT+FIRST*(m+fees)+Q('.001237')*pair+Q('.000004')*triple
    a = below_cutoff(n,price)
    log2 = log_up(2)

    @cache
    def loss(v, erased):
        return charge(v,erased,N,right,top)

    @cache
    def G(v, incidences):
        return geom(v,loss(v,False)+incidences*log2) if v else Q(0)

    @cache
    def B(peers, incidences):
        j = n-1-peers
        return upper_mass(j,loss(j,True)+incidences*log2,True) if j else Q(1)

    @cache
    def direct(incidences):
        return upper_mass(n,loss(n,False)+incidences*log2,False) <= price

    dual_count = 0
    for total_degree, classes in shapes(h):
        if direct(total_degree):
            continue
        zero = n-sum(v for key,v in classes)
        if zero < 0:  # This projected incidence graph requires more than n labels.
            continue
        if zero:
            classes = classes + ((((0,0,total_degree),zero)),)
        g = G(n,total_degree)
        groups = sorted([(B(k,I),v,t,G(v,t*v)/v,Q(1,2**t))
                         for (t,k,I),v in classes],reverse=True)
        # The sum of the top-k masses is bounded by caps, complementary mass,
        # and a product inequality. Equal successive scores need no prefix.
        cost = groups[-1][0]*a
        rest, rest_inc, top_cap = n,total_degree,Q(0)
        for i,(b,v,t,lo,hi) in enumerate(groups[:-1]):
            top_cap += v*hi
            rest -= v
            rest_inc -= t*v
            gap = b-groups[i+1][0]
            if gap:
                mass = min(top_cap,a-G(rest,rest_inc),prefix_mass(n,n-rest,a,g))
                cost += gap*mass
        if cost <= price:
            continue
        if not dual(n,a,g,groups,price):
            return None
        dual_count += 1
    return 'graph_dual' if dual_count else 'graph_prefix'


def cover(m):
    counts, graph_counts, depth = Counter(),Counter(),0
    for n in range(40-m,40):
        for h in range(77-m):
            N = 76-m-h
            todo = [(Q(N,40),Q(N,3),Q(0),Q(N*W[3],3*10**6),0)]
            while todo:
                left,right,bottom,top,d = todo.pop()
                depth = max(depth,d)
                bottom = max(bottom,*(a*left+b*N for a,b in LO))
                top = min(top,*(a*right+b*N for a,b in HI))
                if top < bottom:
                    counts['empty'] += 1
                    continue
                paid = leaf(m,n,N,h,left,right,bottom,top,CONSTANT,FIRST)
                if not paid and 16 <= m <= 18 and n == 40-m and 1 <= h <= 9:
                    paid = graph_cell(m,n,h,N,left,right,bottom,top)
                    if paid:
                        graph_counts[h] += 1
                if paid:
                    counts[paid] += 1
                    continue
                assert d < 28, (m,n,h,left,right,bottom,top)
                if right-left >= 5*(top-bottom):
                    middle = (right+left)/2
                    todo.extend(((left,middle,bottom,top,d+1),(middle,right,bottom,top,d+1)))
                else:
                    middle = (top+bottom)/2
                    todo.extend(((left,right,bottom,middle,d+1),(left,right,middle,top,d+1)))
    return dict(m=m,n_range=[40-m,39],binary_range=[0,76-m],depth=depth,
                leaves=dict(counts),graph_leaves_by_binary_count=dict(graph_counts))


if __name__ == '__main__':
    if len(sys.argv) > 1:
        for m in map(int,sys.argv[1:]):
            print(json.dumps(cover(m)),flush=True)
    else:
        low = [original(m,76,CONSTANT,FIRST) for m in (1,2)]
        assert CONSTANT+3*FIRST >= Q('.0845')
        middle = [cover(m) for m in range(10,23)]
        used = sorted({h for report in middle for h in report['graph_leaves_by_binary_count']})
        print(json.dumps(dict(degree=76,constant=str(CONSTANT),first=str(FIRST),
            pair='.001237',triple='.000004',low=low,middle=middle,
            inherited='3 through 9 and 23 through 76',
            binary_state_counts={h:len(states(h)) for h in used},
            binary_signature_counts={h:len(shapes(h)) for h in used}),indent=2))
