"""Independent interval checker for cap 79, grouping multiple degrees in each box."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
import json

W = tuple(map(Q, ("1","1",".133884",".059219",".031221",".016503",".007420",".002358"))) + (Q(0),)*34
POLY_DEN = 4096


def line(s, t):
    slope = (W[t]/t-W[s]/s)/(Q(1,t)-Q(1,s))
    return slope, W[s]/s - slope/s


VERTICES = (41,8,7,6,5,4,3,2)
LOW = tuple(line(s,t) for s,t in zip(VERTICES,VERTICES[1:]))
TOP = line(41,2)


@cache
def initial_distribution(n, h, s):
    reward = list(W[:n+1])
    for _ in range(h):
        reward = [reward[0]] + [((s-min(j,s))*reward[j]+min(j,s)*reward[j-1])/s
                                 for j in range(1,n+1)]
    for j in reversed(range(n-1)):
        reward[j] = max(reward[j], 2*reward[j+1]-reward[j+2])
    return reward


@cache
def expected(n, h, s, tick):
    return sum(w*comb(n,j)*tick**j*(POLY_DEN-tick)**(n-j)
               for j,w in enumerate(initial_distribution(n,h,s)) if w)/POLY_DEN**n


@cache
def survival(loss_tick, n):
    # e^y <= 1+y+(y^2/2)/(1-y/3) by term ratios in the exponential series.
    y = Q(loss_tick, 512*16*n)
    if y>=3:
        return 0
    return int(POLY_DEN/(1+y+y*y/(2*(1-y/3)))**16)


def assess(m, nlo, nhi, box):
    a,b,c,e = box
    a,b = max(a,Q(nlo,41)), min(b,Q(nhi,2))
    c = max(c,*(s*a+t*nhi for s,t in LOW))
    e = min(e,TOP[0]*b+TOP[1]*nlo)
    box = a,b,c,e
    if a>b or c>e:
        return "empty",box
    R = m+a
    # For each marked singleton erase that unit reciprocal. A marked nonsingleton
    # erases at most one half. Subtract the squared reciprocals of the other rows.
    P = m*max(0,R-1)+c*max(0,R-Q(1,2))
    T = m*max(0,max(0,R-1)**2-(m-1)-b/2)+c*max(0,max(0,R-Q(1,2))**2-m-b/2)
    pay = Q(".0709")+Q(".001102")*P+Q(".0000325")*T
    if pay>=1:
        return "unit",box
    n = 41-m
    for h in (0,4):
        if nlo<h:
            continue
        s = 2 if not h else max(2,min(41,-(-(nlo-3)//(b-Q(3,41)))))
        rem = max(0,b-Q(h,41))
        loss = min(nhi-h+Q(".551314")*rem+Q("1.652736")*e,
                   n*(1+Q(1,2*(n-1)))*rem)
        ltick = -(-512*loss//1)
        if expected(n,h,s,survival(ltick,n))<=pay:
            return ("prefix" if h==0 else "four_rows"),box
    return None,box


def check(m):
    stack = [(0,78-m,tuple(map(Q,(0,39,0,6))),0)]
    labels,deepest = Counter(),0
    while stack:
        lo,hi,box,depth = stack.pop()
        label,(a,b,c,e) = assess(m,lo,hi,box)
        if label:
            labels[label]+=1
            deepest=max(deepest,depth)
            continue
        assert depth<60
        r_weight=(b-a)*(1+Q(17,100)*m)
        u_weight=(e-c)*5
        if hi>lo and (hi-lo)*Q(56,100)>=max(r_weight,u_weight):
            cut=(lo+hi)//2
            stack.extend([(lo,cut,(a,b,c,e),depth+1),(cut+1,hi,(a,b,c,e),depth+1)])
        elif r_weight>=u_weight:
            cut=(a+b)/2
            stack.extend([(lo,hi,(a,cut,c,e),depth+1),(lo,hi,(cut,b,c,e),depth+1)])
        else:
            cut=(c+e)/2
            stack.extend([(lo,hi,(a,b,c,cut),depth+1),(lo,hi,(a,b,cut,e),depth+1)])
    return labels,deepest


if __name__=="__main__":
    for s in range(2,42):
        assert all(a/s+b <= W[s]/s for a,b in LOW) and W[s]/s <= TOP[0]/s+TOP[1]
    assert all(a>=0 and b<=0 for a,b in (*LOW,TOP))
    labels,depth=Counter(),0
    for m in range(24):
        cnt,z=check(m)
        labels.update(cnt)
        depth=max(depth,z)
    assert Q(".0709")+Q(".001102")*24*23+Q(".0000325")*24*23*22>=1
    print(json.dumps(dict(positive_size_profile_cases=24, coupled_degree_range=[0,78],
          singleton_cutoff=24, rational_leaves=labels, total_leaves=sum(labels.values()),
          maximum_depth=depth),indent=2))
