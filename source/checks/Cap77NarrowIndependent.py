"""Second exact check, with independent supports, probability bounds and interval subdivisions."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
import json

WS=[F(k,10**6) for k in (0,1000000,133884,59219,31221,16503,7420,2358)]+[F(0)]*33
ORIG=(F('1.866116'),*WS[1:8]); SHARE=tuple(WS[j]/j for j in range(1,8))
GRID=2**19


def ceiling(x):return -(-x.numerator//x.denominator)


@cache
def rowlog(s):
    x=F(1,s)
    head=sum(x**k/k for k in range(1,27))
    return F(ceiling((head+x**27/(27*(1-x)))*10**9),10**9)


@cache
def sup(j,erase):
    # Test each of the two width-charge supports against every allowed row.
    first=2+erase
    p={s:min(j,s-erase)*rowlog(s-erase) for s in range(first,41)}
    s=max(first+1,min(40,j+erase))
    a=(p[first]-p[s])/(F(1,first)-F(1,s))
    slopes={F(0),max(w*x for w,x in p.items()),max(F(0),a)}
    return [(v,max(F(0),max(x-v/w for w,x in p.items()))) for v in slopes]


def maxlog(j,r,N,erased):return min(a*r+b*N for a,b in sup(j,erased))


@cache
def bernstein(n,j,conditional):
    # De Casteljau recurrence. The input is a lower probability on a common grid.
    vals=SHARE if conditional else ORIG
    scale=420*10**6
    v=[int(x*scale) for x in vals]+[0]
    length=min(n+1,len(v))
    for _ in range(n):
        v=[(GRID-j)*v[k]+j*v[k+1] for k in range(length-1)]+[(GRID-j)*v[length-1]]
        # For n below the support, entries beyond n could affect the unused upper states,
        # but cannot affect v[0] in n steps.
    return F(v[0],scale*GRID**n)


@cache
def poisson_mass(n,loss_tick,conditional):
    if n==0:return F(1)
    loss=F(loss_tick,8192)
    D=2**54
    # 1-y <= exp(-y); repeat directed integer squaring 17 times.
    z=int(D*(1-loss/(n*2**17)));assert 0<=z<=D
    for _ in range(17):z=z*z//D
    return bernstein(n,z*GRID//D,conditional)


def mass(n,charge,conditional=False):return poisson_mass(n,ceiling(8192*charge),conditional)


WIDS=list(range(2,41));LOW=[]
for a in {F(0)}|{(WS[i]/i-WS[i+1]/(i+1))/(F(1,i)-F(1,i+1)) for i in range(2,40)}:
    if a>=0:LOW.append((a,min(F(0),min((WS[i]-a)/i for i in WIDS))))


def pay(m,Rlo,Rhi,ulo,binary,constant,first):
    # Fix the marked index first. Nonbinary reciprocals are at most one third.
    squares=(F(binary,4)+(Rhi-F(binary,2))/3) if binary is not None else Rhi/2
    allr=m+Rlo
    p=m*max(0,allr-1)+ulo*max(0,allr-F(1,2))
    t=m*max(0,max(0,allr-1)**2-m+1-squares)+ulo*max(0,max(0,allr-F(1,2))**2-m-squares)
    return constant+first*(m+ulo)+F(1237,10**6)*p+F(4,10**6)*t


def cut(n,price):
    l,r=0,GRID
    while l+1<r:
        k=(l+r)//2
        if bernstein(n,k,False)>price:l=k
        else:r=k
    assert bernstein(n,r,False)<=price
    return F(n*r,GRID)


@cache
def original_supports(n):
    # Slopes fixed independently. Only their intercepts depend on the finite row set.
    coords=[(F(1,s),WS[s]/s,min(n,s)*rowlog(s)) for s in WIDS]
    return [(a,b,max([F(0)]+[z-a*x-b*y for x,y,z in coords]))
            for a,b in [(F('.55'),F('1.65')),(F('.56'),F('1.68')),(F('.565'),F('1.60'))]]


def direct(m,d,constant=F('.0845'),first=F(0)):
    N=d-m;n=40-m;ys=WS[2]*N/2
    todo=[(F(0),F(N,2),F(0),ys,0)];counts=Counter();maxlevel=0
    while todo:
        x,X,y,Y,lvl=todo.pop();maxlevel=max(maxlevel,lvl)
        y=max(y,*(a*x+b*N for a,b in LOW));Y=min(Y,WS[2]*X)
        if y>Y:counts['excluded']+=1;continue
        z=pay(m,x,X,y,None,constant,first);c=min(maxlog(n,X,N,False),*(a*X+b*Y+k*N for a,b,k in original_supports(n)))
        if z>=1 or mass(n,c)<=z:counts['paid']+=1;continue
        assert lvl<26,(m,d,x,X,y,Y)
        if X-x>3*(Y-y):
            split=(x+2*X)/3;todo.extend([(x,split,y,Y,lvl+1),(split,X,y,Y,lvl+1)])
        else:
            split=(2*y+Y)/3;todo.extend([(x,X,y,split,lvl+1),(x,X,split,Y,lvl+1)])
    return dict(m=m,degree=d,intervals=sum(counts.values()),max_depth=maxlevel)


def mixed(m,n,N,h,x,X,constant,first):
    u=max(WS[2]*h/2,*(a*x+b*N for a,b in LOW))
    z=pay(m,x,X,u,h,constant,first)
    if z>=1:return 'unit'
    if mass(n,maxlog(n,X,N,False))<=z:return 'prefix'
    A=cut(n,z); constraints=[]
    for t in range(min(n-1,h)+1):
        j=n-1-t
        c=maxlog(j,X-F(h,2),N-h,True)+min(2,j)*(h-t)*rowlog(2) if j else F(0)
        constraints.append((t*2**t,mass(j,c,True)))
    # Enumerate endpoint intersections in the incidence price delta. This solves
    # the two-variable affine majorization even when no individual t is extremal.
    deltas={F(0)}|{(v-w)/(k-l) for (k,v),(l,w) in combinations(constraints,2) if (v-w)*(k-l)>0}
    if min(A*max(f-t*delta for t,f in constraints)+2*h*delta for delta in deltas)<=z:return 'incidences'
    return None


def conditional(m,d,constant=F('.0845'),first=F(0)):
    N=d-m;counts=Counter();depth=0
    for b in (range(1,m+1) if m else (0,)):
        for h in range(N+1):
            low=F(h,2);work=[(low,low+F(N-h,3),0)]
            while work:
                x,X,lvl=work.pop();depth=max(depth,lvl)
                paid=mixed(m,40-b,N,h,x,X,constant,first)
                if paid:counts[paid]+=1;continue
                assert lvl<24,(m,b,h,x,X,lvl)
                mid=(2*x+X)/3;work.extend(((x,mid,lvl+1),(mid,X,lvl+1)))
    return dict(m=m,degree=d,counts=dict(counts),max_depth=depth)


def controls():
    labels=frozenset(range(4));rows=[frozenset(c) for k in range(1,5) for c in combinations(labels,k)]
    systems=events=0
    for lists in product(rows,repeat=3):
        systems+=1
        binary=[a for a in lists if len(a)==2];ts=[]
        words=list(product(*lists));total=len(words)
        for c in labels:
            t=sum(c in a for a in binary);ts.append(t)
            peers=set().union(*(r-{c} for r in binary if c in r));assert len(peers)<=t
            avoiding=[g for g in words if c not in g]
            assert len(avoiding)*2**t<=total
            if avoiding:
                events+=1
                assert all(peers<=set(g) for g in avoiding)
        assert sum(ts)==2*len(binary)
    m,n,N,s=18,22,58,22;A=F(19,10)
    R=F(N,s)+m;price=F('.0845')+F('.001237')*m*(R-1)+F('.000004')*m*((R-1)**2-(m-1)-F(N,s*s))
    def exact(v,n,p):return sum(w*comb(n,k)*p**k*(1-p)**(n-k) for k,w in enumerate(v))
    orig=exact(ORIG,n,A/n);cond=A*exact(SHARE,n-1,F(s-2,s-1)**N)
    assert n*F(s-1,s)**N<A and min(orig,cond)>price
    return dict(four_colour_three_row_systems=systems,positive_marked_events=events,
        mean_comparison_control=dict(m=m,rows=N,width=s,test_mean=str(A),original=float(orig),
            marked=float(cond),price=float(price)))


if __name__=='__main__':
    original_domains={9:76,12:74,16:71};marked_domains={17:71,18:71,19:71,20:71,21:72,22:73,23:76,24:76,25:76}
    print(json.dumps(dict(direct=[direct(m,d) for m,d in original_domains.items()],
        conditional=[conditional(m,d) for m,d in marked_domains.items()],controls=controls()),indent=2))
