"""Exact rational rectangle check for the marked erasure of binary rows."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, factorial
import json

W = (0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358) + (0,)*33
PHI = (1866116, *W[1:8])
RHO = tuple(420*W[k]//k for k in range(1,8))
DEN = 2**17
TICK = 2**15


def ceil(x):
    return -(-x.numerator//x.denominator)


@cache
def log_up(s):
    # 2*atanh(1/(2s-1)), including a geometric bound on the positive tail.
    z=Q(1,2*s-1)
    value=2*(sum(z**(2*j+1)/(2*j+1) for j in range(8))+z**17/(17*(1-z*z)))
    return Q(ceil(value*2**30),2**30)


def envelope(pts,upper):
    corners=[]
    for x,y in sorted(pts):
        while len(corners)>1:
            (u,v),(a,b)=corners[-2:]
            det=(b-v)*(x-a)-(y-b)*(a-u)
            if (det<=0 if upper else det>=0):corners.pop()
            else:break
        corners.append((x,y))
    return [((v-y)/(u-x), y-x*(v-y)/(u-x)) for (x,y),(u,v) in zip(corners,corners[1:])]


@cache
def lines(j,erased):
    pts=[(Q(0),Q(0))]+[(Q(1,s),min(j,s-erased)*log_up(s-erased)) for s in range(2+erased,41)]
    result=envelope(pts,True)
    assert all(a>=0 and b>=0 and all(y<=a*x+b for x,y in pts) for a,b in result)
    return result


LOW=envelope([(Q(0),Q(0))]+[(Q(1,s),Q(W[s],10**6*s)) for s in range(2,41)],False)


@cache
def planes(n):
    # Supporting planes for an upper logarithmic charge using both scalar row statistics.
    pts=[(Q(0),Q(0),Q(0))]+[(Q(1,s),Q(W[s],10**6*s),min(n,s)*log_up(s)) for s in range(2,41)]
    result=set()
    candidates=[pts[0]]+[pts[s-1] for s in [2,3,4,5,6,7,8,n,40]]
    for (x,y,z),(x1,y1,z1),(x2,y2,z2) in combinations(candidates,3):
        det=(x1-x)*(y2-y)-(x2-x)*(y1-y)
        if not det:continue
        a=((z1-z)*(y2-y)-(z2-z)*(y1-y))/det
        b=((x1-x)*(z2-z)-(x2-x)*(z1-z))/det
        if a<0 or b<0:continue
        c=max(k-a*r-b*u for r,u,k in pts)
        if c==z-a*x-b*y:
            result.add((a,b,c))
    assert result and all(c>=0 for a,b,c in result)
    return sorted(result)


@cache
def binomial(n,p,erased):
    vals=RHO if erased else PHI
    return Q(sum(w*comb(n,k)*p**k*(DEN-p)**(n-k) for k,w in enumerate(vals) if k<=n),
             10**6*(420 if erased else 1)*DEN**n)


@cache
def by_loss(n,t,erased):
    if not n:return Q(1)
    x=Q(t,TICK*n*16)
    base=sum((-x)**j/factorial(j) for j in range(6))
    p=int(DEN*max(0,base)**16)
    assert 0<=p<=DEN
    return binomial(n,p,erased)


def upper_mass(n,loss,erased):
    return by_loss(n,ceil(TICK*loss),erased)


def lower_price(m,r,h,u,constant=Q('.0845'),first=Q(0)):
    R=m+r
    P=m*max(0,R-1)+u*max(0,R-Q(1,2))
    T=m*max(0,max(0,R-1)**2-(m-1)-h/2)+u*max(0,max(0,R-Q(1,2))**2-m-h/2)
    return constant+first*(m+u)+Q('.001237')*P+Q('.000004')*T


def below_cutoff(n,z):
    lo,hi=0,DEN
    while lo<hi:
        mid=(lo+hi)//2
        if binomial(n,mid,False)<=z:hi=mid
        else:lo=mid+1
    assert binomial(n,lo,False)<=z
    return Q(n*lo,DEN)


def charge(j,h,r,N,erased):
    return min(a*r+b*N for a,b in lines(j,erased))+min(2,j)*h*log_up(2)


def mark_leaf(m,n,N,h,lo,hi,constant,first):
    u=max(Q(h*W[2],2*10**6),*(a*lo+b*N for a,b in LOW))
    price=lower_price(m,lo,hi,u,constant,first)
    if price>=1:return 'unit'
    if upper_mass(n,charge(n,0,hi,N,False),False)<=price:return 'original'
    cutoff=below_cutoff(n,price)
    bounds=[]
    for t in range(min(h,n-1)+1):
        j=n-1-t
        loss=charge(j,h-t,hi-Q(h,2),N-h,True) if j else 0
        bounds.append(upper_mass(j,loss,True))
    for alpha in set(max(bounds[0],b) for b in bounds):
        delta=max([Q(0)]+[(b-alpha)/(t*2**t) for t,b in enumerate(bounds) if t])
        if cutoff*alpha+2*h*delta<=price:return 'binary'
    return None


def boxed(m,degree,constant=Q('.0845'),first=Q(0)):
    N=degree-m;counts=Counter();deep=0
    for n in (range(40-m,40) if m else (40,)):
        for h in range(N+1):
            lo=Q(h,2);tasks=[(lo,lo+Q(N-h,3),0)]
            while tasks:
                lo,hi,d=tasks.pop();deep=max(deep,d)
                leaf=mark_leaf(m,n,N,h,lo,hi,constant,first)
                if leaf:
                    counts[leaf]+=1;continue
                if d==24:raise ValueError((m,degree,n,h,float(lo),float(hi)))
                mid=(lo+hi)/2
                tasks.extend(((lo,mid,d+1),(mid,hi,d+1)))
    return dict(m=m,degree=degree,n_values=m,binary_counts=N+1,leaves=dict(counts),depth=deep)


def original(m,degree,constant=Q('.0845'),first=Q(0)):
    N=degree-m;n=40-m;counts=Counter();deep=0
    tasks=[(Q(0),Q(N,2),Q(0),Q(W[2]*N,2*10**6),0)]
    while tasks:
        l,h,a,b,d=tasks.pop();deep=max(deep,d)
        a=max(a,*(s*l+t*N for s,t in LOW));b=min(b,Q(W[2],10**6)*h)
        if b<a:counts['empty']+=1;continue
        price=lower_price(m,l,h,a,constant,first)
        if price>=1:counts['unit']+=1;continue
        loss=min(s*h+t*b+u*N for s,t,u in planes(n))
        loss=min(loss,charge(n,0,h,N,False))
        if upper_mass(n,loss,False)<=price:counts['original']+=1;continue
        if d==30:raise ValueError((m,l,h,a,b))
        if h-l>5*(b-a):
            mid=(l+h)/2;tasks.extend(((l,mid,a,b,d+1),(mid,h,a,b,d+1)))
        else:
            mid=(a+b)/2;tasks.extend(((l,h,a,mid,d+1),(l,h,mid,b,d+1)))
    return dict(m=m,degree=degree,planes=len(planes(n)),leaves=dict(counts),depth=deep)


if __name__=='__main__':
    # Distinct forced labels need not be assumed. n runs through every positive
    # possibility for the actual number of eligible colours, including 40-m.
    degrees={17:71,18:71,19:71,20:71,21:72,22:73,23:76,24:76,25:76}
    report=[boxed(m,d) for m,d in degrees.items()]
    print(json.dumps(dict(original=[original(m,d) for m,d in [(9,76),(12,74),(16,71)]],conditional=report,
                          binary_one_row=dict(incidences=2,miss_masses=['1/2','1/2'])),indent=2))
