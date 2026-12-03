"""Exact checks of the split missed-colour payment and its smaller-singleton domains."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, prod
from pathlib import Path
import json

from cap79_suffix import LOW, TIME, G, W

B, C, K = Q(".0845"), Q(".001237"), Q(".000004")
DATA = json.loads(Path(__file__).with_name("Cap77MarkPaymentRows.json").read_text())


def numerical_profile(system):
    m = system["singletons"]
    rows = system.get("rows") or [[i] for i in range(m)] + [range(m, 40)] * (76-m)
    rows = list(map(frozenset, rows))
    assert len(rows) == 76
    labels = range(m, 40)
    single = {a: prod(Q(len(row-{a}), len(row)) for row in rows) for a in labels}
    joint = {a: sum(prod(Q(len(row-{a,b}), len(row)) for row in rows)
                    for b in labels if b != a) for a in labels}
    n = len(labels)
    A, M2 = sum(single.values()), sum(joint.values())
    p = A/n
    hinge = sum((3-j)*comb(n,j)*p**j*(1-p)**(n-j) for j in range(3))
    only = sum(pa*(1-joint[a]/pa/(n-1))**(n-1) for a,pa in single.items() if pa)
    joint_bound = (554004-149999*A+12275*M2+123096*hinge+2349803*only)/3000000
    x = [Q(1,len(r)) for r in rows]
    y = [W[len(r)]/len(r) for r in rows]
    R, squares = sum(x), sum(t*t for t in x)
    P = sum(v*(R-t) for v,t in zip(y,x))
    T = sum(v*((R-t)**2-squares+t*t) for v,t in zip(y,x))
    price = B+C*P+K*T
    assert joint_bound < price
    return joint_bound, price


@cache
def mass(n, charge_tick, protected):
    # e^x <= 1+x+(x²/2)/(1−x/3). Independent upper exponential bound.
    den = 32768
    x = Q(charge_tick, 1024*32*n)
    assert 0 <= x < 3
    tick = int(den/(1+x+x*x/(2*(1-x/3)))**32)
    w = W[1:8] if protected else (Q("1.866116"), *W[1:8])
    return sum(t*comb(n,j)*tick**j*(den-tick)**(n-j) for j,t in enumerate(w))/den**n


def verify_box(m, degree, *, protected=False, margin=Q(0)):
    N, n = degree-m, 40-m-int(protected)
    pending = [(Q(0),Q(N,2),Q(0),W[2]*N/2,0)]
    counts, depth = Counter(), 0
    while pending:
        l,h,a,b,k = pending.pop()
        depth = max(depth,k)
        a = max(a, *(s*l+t*N for s,t in LOW))
        b = min(b, W[2]*h)
        if b < a:
            counts["infeasible"] += 1
            continue
        R = m+l
        pair = m*max(0,R-1)+a*max(0,R-Q(1,2))
        triple = m*max(0,max(0,R-1)**2-(m-1)-h/2) + a*max(0,max(0,R-Q(1,2))**2-m-h/2)
        price = B+C*pair+K*triple-margin
        if price >= 1:
            counts["unit"] += 1
            continue
        loss = min(N+G*h+(TIME-G)*b, n*(1+Q(1,2*(n-1)))*h)
        tick = -(-1024*loss//1)
        if mass(n,tick,protected) <= price:
            counts["prefix"] += 1
            continue
        assert k < 40
        if h-l >= 5*(b-a):
            v=(l+h)/2
            pending.extend([(l,v,a,b,k+1),(v,h,a,b,k+1)])
        else:
            v=(a+b)/2
            pending.extend([(l,h,a,v,k+1),(l,h,v,b,k+1)])
    return dict(leaves=counts, maximum_depth=depth)


def main():
    # The 41-to-8 hull edge inherited from cap 79 has both ordinates zero.
    assert all(slope >= 0 and intercept <= 0 and
               all(slope/s+intercept <= W[s]/s for s in range(2,41))
               for slope,intercept in LOW)
    assert B+C*27*26+K*27*26*25 > 1
    profiles = [numerical_profile(s) for s in DATA["systems"]]
    mixture = sum(Q(i,10**7)*v[0] for i,v in zip(DATA["masses"],profiles))
    assert Q(".147564") < mixture < Q(".147565")
    price = B+C*76*75*Q(".15635")/Q("4.1")**2+K*76*75*74*Q(".15635")/Q("4.1")**3
    assert price < Q(".153908")
    domains = [(0,75),*((m,76) for m in range(1,9)),(26,76)]
    cover = {str(m):verify_box(m,d) for m,d in domains}
    protected = {str(m):verify_box(m,76,protected=True,margin=Q('.12' if 9<=m<=25 else '.05'))
                 for m in range(27)}
    degree_limits = [75,75,74,73,73,72,71,70,69,68,67,66,65,64,63,62,61]
    middle = {str(m):dict(degree=d, **verify_box(m,d)) for m,d in enumerate(degree_limits,9)}
    print(json.dumps(dict(profiles=[dict(bound=float(b),price=float(p)) for b,p in profiles],
        mixture_upper=float(mixture), common_price_cost=str(price),
        independent_cover=cover, singleton_only_payment_from=27,
        protected_label_slack='.05 (0.12 for 9 through 25 singleton rows)', protected_label_cover=protected, partial_degree_cover=middle),indent=2))


if __name__ == "__main__":
    main()
