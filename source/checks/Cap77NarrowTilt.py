"""Certify the degree-76 positive-singleton price by tilted arithmetic–geometric means."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import factorial
import json

from Cap77Narrow import (DEN,W,below_cutoff,ceil,envelope,log_up,original,upper_mass)

CONST,FIRST=Q('.0745'),Q('.00412')


@cache
def supports(j,erased):
    pts={s:(Q(1,s),Q(W[s],10**6*s),min(j,s-erased)*log_up(s-erased)) for s in range(3,41)}
    planar=envelope([(x,z) for x,y,z in pts.values()],True)
    bounds={(a,Q(0),c) for a,c in planar}
    for i,k,l in combinations(sorted({3,4,5,6,7,8,40,max(3,min(40,j+erased))}),3):
        x,y,z=pts[i];x1,y1,z1=pts[k];x2,y2,z2=pts[l]
        det=(x1-x)*(y2-y)-(x2-x)*(y1-y)
        if not det:continue
        a=((z1-z)*(y2-y)-(z2-z)*(y1-y))/det
        b=((x1-x)*(z2-z)-(x2-x)*(z1-z))/det
        c=z-a*x-b*y
        if min(a,b)>=0 and all(v<=a*xx+b*yy+c for xx,yy,v in pts.values()):bounds.add((a,b,c))
    assert all(a>=0 and b>=0 and all(v<=a*x+b*y+c for x,y,v in pts.values()) for a,b,c in bounds)
    return bounds


def charge(n,erased,N,r,u):return min(a*r+b*u+c*N for a,b,c in supports(n,erased))


LO,HI=[envelope([(Q(1,s),Q(W[s],10**6*s)) for s in range(3,41)],upper) for upper in (False,True)]


def geom(n,c):
    if not n:return Q(0)
    x=c/(16*n);v=sum((-x)**k/factorial(k) for k in range(6));return Q(n*int(DEN*max(0,v)**16),DEN)


@cache
def powers(n,h):
    result=[]
    for tick in (8,16,24,32,40,47,52,56,59,61,62,63):
        q=Q(tick,64);z=q**(2*h);lo,hi=0,DEN+1
        while hi-lo>1:
            mid=(lo+hi)//2
            if mid**n*z.denominator<=DEN**n*z.numerator:lo=mid
            else:hi=mid
        result.append((q,Q(lo,DEN)))
    return result


def tilted(n,h,a,g,bs,z):
    # Floating arithmetic selects a proposal. Only the final exact inequality accepts a box.
    if not h:return False
    base=bs[0];ts=list(range(1,len(bs)));ds=[float(bs[t]-base) for t in ts];weights=[t*2**t for t in ts]
    dmax=max([0.]+[v/w for v,w in zip(ds,weights)]);best=None
    for q,p in powers(n,h):
        denom=[1-float(q)**t for t in ts]
        for k in range(9):
            delta=k*dmax/8;excess=max([0.]+[(v-w*delta)/y for v,w,y in zip(ds,weights,denom)])
            score=float(a*base)+(float(a)-float(g*p))*excess+2*h*delta
            if best is None or score<best[0]:best=(score,q,p,delta)
    if best[0]>float(z)+1e-7:return False
    _,q,p,d=best;delta=Q(round(d*10**9),10**9)
    bump=max([Q(0)]+[(bs[t]-base-t*2**t*delta)/(1-q**t) for t in ts])
    return a*base+(a-g*p)*bump+2*h*delta<=z


def leaf(m,n,N,h,l,r,v,u,constant=CONST,first=FIRST):
    # N is the exact count of widths at least three. Binary rows are separate.
    x=m+l+Q(h,2);y=v+Q(h*W[2],2*10**6);squares=Q(h,4)+r/3
    pair=m*max(0,x-1)+y*max(0,x-Q(1,2))
    triple=m*max(0,max(0,x-1)**2-(m-1)-squares)+y*max(0,max(0,x-Q(1,2))**2-m-squares)
    z=constant+first*(m+y)+Q('.001237')*pair+Q('.000004')*triple
    if z>=1:return 'unit'
    orig=h*min(2,n)*log_up(2)+charge(n,False,N,r,u)
    if upper_mass(n,orig,False)<=z:return 'original'
    a=below_cutoff(n,z);untouched=max(0,n-2*h)
    reserve=geom(untouched,charge(untouched,False,N,r,u)) if untouched else Q(0)
    bounds=[]
    for t in range(min(h,n-1)+1):
        j=n-1-t;c=(h-t)*min(j,2)*log_up(2)+charge(j,True,N,r,u) if j else 0
        bounds.append(upper_mass(j,c,True))
    lines=[(t*2**t,b) for t,b in enumerate(bounds)]
    for delta in {Q(0)}|{(b-c)/(t-k) for (t,b),(k,c) in combinations(lines,2) if (b-c)*(t-k)>0}:
        alpha=max(b-t*delta for t,b in lines)
        if a*alpha-(alpha-bounds[0])*reserve+2*h*delta<=z:return 'incidences'
    if tilted(n,h,a,geom(n,orig),bounds,z):return 'tilted'
    return None


def check(m):
    records=Counter();depth=0
    for n in range(40-m,40):
        for h in range(77-m):
            N=76-m-h
            todo=[(Q(N,40),Q(N,3),Q(0),Q(W[3]*N,3*10**6),0)]
            while todo:
                l,r,v,u,d=todo.pop();depth=max(depth,d)
                v=max(v,*(x*l+y*N for x,y in LO));u=min(u,*(x*r+y*N for x,y in HI))
                if v>u:records['empty']+=1;continue
                paid=leaf(m,n,N,h,l,r,v,u)
                if paid:records[paid]+=1;continue
                assert d<28,(m,n,h,l,r,v,u)
                if r-l>=5*(u-v):
                    mid=(r+l)/2;todo.extend(((l,mid,v,u,d+1),(mid,r,v,u,d+1)))
                else:
                    mid=(v+u)/2;todo.extend(((l,r,v,mid,d+1),(l,r,mid,u,d+1)))
    return dict(m=m,maximum_depth=depth,leaves=dict(records))


if __name__=='__main__':
    low=[original(m,76,CONST,FIRST) for m in (1,2)]
    assert CONST+FIRST*3>=Q('.0845')
    mid=[check(m) for m in range(10,23)]
    c=CONST+FIRST*76*Q('.15635')/Q('4.1')+Q('.001237')*76*75*Q('.15635')/Q('4.1')**2+Q('.000004')*76*75*74*Q('.15635')/Q('4.1')**3
    assert c+Q(1,2000)<Q('.15635')
    print(json.dumps(dict(degree=76,first=str(FIRST),constant=str(CONST),low=low,middle=mid,graph_cost=str(c),
        inherited='3 to 9 and at least 23',zero_singleton='open at these coefficients'),indent=2))
