"""Independent exact profile checks for the two-neighbour counting bound.

Run with Python's standard library. The Lean certificate uses a cubical
subdivision and the sixteenth power of a cubic. This replay picks its split
from the immediately decidable children and uses a direct exponential series.
"""
from collections import Counter
from fractions import Fraction as F
import json

T = F("2.20405")
G = F(".551314")
GAMMA = F(".70592")
C = F("2.3252")
L = F("4.4")
MARK = F(".181")
WEIGHTS = tuple(map(F, ("0", "1", ".133884", ".059219", ".031221",
                       ".016503", ".007420", ".002358")))


def exp_interval(x):
    assert 0 <= x < 9
    partial = term = F(1)
    for i in range(1, 33):
        term *= x / i
        partial += term
    return partial, partial + term*x/33/(1-x/34)


def growth(q, d):
    numerator = (1+T)*q-d-d/L*(G+(T-G)*MARK)
    lower, upper = exp_interval(T)
    return numerator/upper, numerator/lower


def classify(q, dmax, b, c, box):
    ul, uh, rl, rh = box
    if rh < ul or F("16.1")+7*uh < rl or F("13.4")+F("11.1")*uh < rl:
        return "infeasible"
    paid = b+c*max(0,rl-1)*ul
    if paid >= 1:
        return "mark_at_most_one"
    d = min(dmax, q*rh-(q-1)*ul)
    mean = max(F(0), ((1+T)*q-d-G*rh-(T-G)*uh)/F("9.06165"),
               (4*q-d-G*rh-(3-G)*uh)/F("20.086"))
    # Freezing the Taylor argument at 6 shortens the calculation on
    # inconsistent or very low degree boxes. Monotonicity preserves the bound.
    exponent = min(F(6), GAMMA*mean)
    if C <= paid*exp_interval(exponent)[0]:
        return "coupon"
    return None


def certify(q, dmax, b, c):
    sizes = range(1, q+1)
    for s in sizes:
        w = WEIGHTS[s] if s < len(WEIGHTS) else F(0)
        x, y = F(1,s), w/s
        assert 1 <= q*x-(q-1)*y
        assert x <= F("16.1")/82+7*y
        assert x <= F("13.4")/82+F("11.1")*y
    cache = {}
    def status(box):
        if box not in cache:
            cache[box] = classify(q, dmax, b, c, box)
        return cache[box]

    def check(box, depth):
        answer = status(box)
        if answer:
            return Counter({answer: 1}), depth
        assert depth < 32, ("interval unresolved", box)
        ul, uh, rl, rh = box
        u, r = (ul+uh)/2, (rl+rh)/2
        axes = [[(ul,u,rl,rh), (u,uh,rl,rh)],
                [(ul,uh,rl,r), (ul,uh,r,rh)]]
        axis = max(range(2), key=lambda i: (
            sum(status(child) is not None for child in axes[i]),
            (uh-ul)*F(6,5) if i==0 else rh-rl))
        (a,da), (z,dz) = [check(child,depth+1) for child in axes[axis]]
        return a+z, max(da,dz)

    leaves, depth = check((F(0),F(82),F(0),F(82)),0)
    moment = b+c*dmax*(dmax-1)*MARK/L**2
    subfull = growth(q,dmax)[0]
    full = growth(q,dmax+1)[0]
    assert subfull > L and full > 0 and moment < MARK
    return {"palette":q, "cap":dmax+1, "b":str(b), "c":str(c),
            "leaf_counts":dict(leaves), "maximum_depth":depth,
            "growth_lower":float(subfull), "full_growth_lower":float(full),
            "moment_upper_exact":str(moment), "moment_upper":float(moment)}


def single_tangent_control(time, sizes):
    """Disprove the scalar deduction using only one tangent, on actual list sizes."""
    q, d = 43, len(sizes)
    xs = [F(1,s) for s in sizes]
    ys = [(WEIGHTS[s] if s < len(WEIGHTS) else 0)*x for s,x in zip(sizes,xs)]
    r, u = sum(xs), sum(ys)
    pair = r*u - sum(x*y for x,y in zip(xs,ys))
    # An upper bound on the tangent floor gives a lower bound on the envelope.
    mean_hi = max(0, ((1+time)*q-d-G*r-(time-G)*u)/exp_interval(time)[0])
    coupon_lo = min(1, C/exp_interval(GAMMA*mean_hi)[1])
    payment = F(".056")+pair/500
    assert coupon_lo > payment
    return {"time":str(time), "list_histogram":dict(Counter(sizes)),
            "single_tangent_envelope_lower":float(coupon_lo),
            "pair_payment":float(payment)}


def main():
    assert exp_interval(T)[1] < F("9.06165") and exp_interval(F(3))[1] < F("20.086")
    positive = [certify(43,82,F(".056"),F(1,500)),certify(42,79,F(".059"),F(".002083"))]
    negative = []
    for q,d in [(43,83),(42,80)]:
        upper = growth(q,d)[1]
        assert upper < L
        negative.append({"palette":q,"cap":d+1,"subfull_degree":d,
                         "growth_upper":float(upper),"required":float(L)})
    one_time = [single_tangent_control(T, [1]*20+[43]*62),
                single_tangent_control(F(3),[5]*82)]
    print(json.dumps({"profile_certificates":positive,"control_growth_failures":negative,
                      "control_single_tangent":one_time},indent=2))


if __name__ == "__main__":
    main()
