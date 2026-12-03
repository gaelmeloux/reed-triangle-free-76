"""Exact closed-box proof of the four-deferred-row coupon bound at (41,79).

Uses integer binomial numerators and rational vertices, logarithm bounds and
Taylor bounds. Run with an unmodified Python 3 interpreter.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm
import json


COLORS = 41
G, TIME = map(Q, (".551314", "2.20405"))
B, C, K = map(Q, (".0709", ".001102", ".0000325"))
ELL, MOMENT = Q("4.1"), Q(".182")
W = tuple(map(Q, ("0", "1", ".133884", ".059219", ".031221",
                  ".016503", ".007420", ".002358"))) + (Q(0),) * 34
DEN = 65536


def segment(s,t):
    x, y = Q(1,s), W[s]/s
    slope = (W[t]/t-y)/(Q(1,t)-x)
    return slope, y-slope*x


LOW = tuple(segment(s,t) for s,t in zip((41,8,7,6,5,4,3),(8,7,6,5,4,3,2)))
HIGH = segment(41,2)


def cap_coefficients():
    assert all(a>=0 for a,_ in LOW) and HIGH[0]>=0
    for s in range(2,42):
        x,y = Q(1,s),W[s]/s
        assert all(a*x+b<=y for a,b in LOW)
        assert y<=HIGH[0]*x+HIGH[1]
        # h(s) is the sum of s^-j/(j+2). Bound its tail by a geometric series.
        upper=sum(x**j/(j+2) for j in range(28))+x**28/(30*(1-x))
        assert upper<=G+(TIME-G)*W[s]
    return True


@cache
def reward(n,v):
    vals=list((Q(1), *W[1:n+1]))
    if v:
        for _ in range(4):
            vals=[vals[0]] + [vals[j]+min(1,Q(j,v))*(vals[j-1]-vals[j])
                               for j in range(1,n+1)]
    # Construct one decreasing convex majorant from the right.
    for j in range(n-2,-1,-1):
        vals[j]=max(vals[j],2*vals[j+1]-vals[j+2])
    assert all(vals[j]>=vals[j+1] for j in range(n))
    assert all(vals[j]+vals[j+2]>=2*vals[j+1] for j in range(n-1))
    scale=lcm(*(v.denominator for v in vals))
    weights=tuple(int(vals[j]*scale)*comb(n,j) for j in range(n+1))
    return weights,scale


@cache
def lower_prob(loss,n):
    # For x>=0 the Taylor polynomial of odd degree five lower-bounds exp(-x).
    # Round the charge upward first so neighbouring boxes reuse the same mass.
    x=loss/(16*n)
    term=total=Q(1)
    for i in range(1,6):
        term*=-x/i
        total+=term
    return min(DEN,int(DEN*max(Q(0),total)**16))


@cache
def binomial(n,v,numer):
    weights,scale=reward(n,v)
    return Q(sum(w*numer**j*(DEN-numer)**(n-j) for j,w in enumerate(weights) if w),
             scale*DEN**n)


def bound(n,N,r,u,v):
    h=4 if v else 0
    rr=max(0,r-Q(h,41))
    tr=min((N-h)+G*rr+(TIME-G)*u,n*(1+Q(1,2*(n-1)))*rr)
    # Round upward to 1/256 before the exponential.
    loss=Q(-(-256*tr//1),256)
    return binomial(n,v,lower_prob(loss,n))


def payment(m,rl,rh,ul,uh):
    R=m+rl
    pair=max(0,R*(m+ul)-m-uh/2)
    triple=max(0,(m+ul)*max(0,R*R-m-rh/2)-2*(m+rh)*(m+uh/2)+2*m)
    return B+C*pair+K*triple


def examine(m,N,lo,hi,ul,uh):
    n=41-m
    ul=max(ul,*(a*lo+b*N for a,b in LOW))
    uh=min(uh,HIGH[0]*hi+HIGH[1]*N)
    if ul>uh:
        return "empty",ul,uh
    pay=payment(m,lo,hi,ul,uh)
    if pay>=1:
        return "unit",ul,uh
    if bound(n,N,hi,uh,0)<=pay:
        return "prefix",ul,uh
    if N>=4:
        v=max(2,min(41,-(-(N-3)/(hi-Q(3,41))//1)))
        if bound(n,N,hi,uh,int(v))<=pay:
            return "four_rows",ul,uh
    return None,ul,uh


def cover(m,N):
    stack=[(Q(N,41),Q(N,2),Q(0),Q(N,2)*W[2],0)]
    stats=Counter()
    max_depth=0
    while stack:
        lo,hi,ul,uh,depth=stack.pop()
        label,ul,uh=examine(m,N,lo,hi,ul,uh)
        if label:
            stats[label]+=1
            max_depth=max(max_depth,depth)
            continue
        if depth>=35:
            raise AssertionError((m,N,tuple(map(str,(lo,hi,ul,uh))),depth))
        # r controls the degree threshold in the continuation operator.
        if 3*(uh-ul)>hi-lo:
            mid=(ul+uh)/2
            stack.extend([(lo,hi,ul,mid,depth+1),(lo,hi,mid,uh,depth+1)])
        else:
            mid=(lo+hi)/2
            stack.extend([(lo,mid,ul,uh,depth+1),(mid,hi,ul,uh,depth+1)])
    return stats,max_depth


def exp_upper(x):
    term=result=Q(1)
    for i in range(1,29):
        term*=x/i
        result+=term
    return result+term*x/29/(1-x/30)


def uniform_control():
    m,n,N=17,24,61
    def expectation(v,steps):
        prob=Q(n-1,n)**steps
        weights,scale=reward(n,v)
        return sum(w*prob**j*(1-prob)**(n-j) for j,w in enumerate(weights))/scale
    before=expectation(0,N)
    after=expectation(n,N-4)
    R=m+Q(N,n)
    payment=B+C*m*(R-1)+K*m*((R-1)**2-(m-1+Q(N,n**2)))
    counts=[0]*n+[1]
    for _ in range(N):
        nxt=[(n-j)*v for j,v in enumerate(counts)]
        for j in range(1,n+1):
            nxt[j-1]+=j*counts[j]
        counts=nxt
    actual=sum(counts[j]*W[j] for j in range(n+1))/n**N
    assert sum(counts)==n**N and actual<after<payment<before
    # On two labels, a singleton forcing b twice leaves a absent. A fictitious
    # maximal hit at the second draw leaves zero. The raw mark reverses the order.
    assert W[0]<W[1] and max(W)==1
    return dict(distinct_singletons=m,full_rows_on_remaining_colours=N,
                actual_mark=float(actual),four_row_bound=float(after),
                payment=float(payment),no_deferred_rows_bound=float(before))


def main():
    assert cap_coefficients()
    total=Counter()
    max_depth=0
    domains=0
    for m in range(24):
        for N in range(79-m):
            cnt,depth=cover(m,N)
            total.update(cnt);max_depth=max(depth,max_depth);domains+=1
    assert B+C*24*23+K*24*23*22>1
    e=exp_upper(TIME)
    growth=[((1+TIME)*41-d-d/ELL*(G+(TIME-G)*MOMENT))/e for d in (78,79)]
    marked=B+C*78*77*MOMENT/ELL**2+K*78*77*76*MOMENT/ELL**3
    assert growth[0]>ELL and growth[1]>0 and marked<MOMENT
    exp_lower=sum(TIME**j/factorial(j) for j in range(29))
    next_subfull=((1+TIME)*41-79-79/ELL*(G+(TIME-G)*MOMENT))/exp_lower
    cap77_subfull=((1+TIME)*40-76-76/ELL*(G+(TIME-G)*MOMENT))/exp_lower
    assert next_subfull<ELL and cap77_subfull<Q("4.013265")<ELL
    print(json.dumps(dict(colours=41,cap=79,activity=str(ELL),mark_limit=str(MOMENT),
        coefficients=list(map(str,(B,C,K))),small_singleton_domains=domains,
        closed_box_leaves=dict(total),maximum_depth=max_depth,
        subfull_growth_lower=float(growth[0]),full_growth_lower=float(growth[1]),
        same_chart_subfull_at_cap80_upper=float(next_subfull),
        same_chart_subfull_at_cap77_with_40_colours_upper=float(cap77_subfull),
        mark_budget=str(marked),mark_budget_upper=float(marked),
        strict_profile_control=uniform_control()),indent=2))


if __name__=='__main__':
    main()
