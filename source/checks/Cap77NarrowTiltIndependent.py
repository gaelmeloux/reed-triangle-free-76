"""Independent dual/interval check at the .0745+.00412 U degree-76 price."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json

from Cap77NarrowIndependent import WS,rowlog,ceiling,mass,cut,direct


WIDTH=list(range(3,41));XY=[(F(1,i),WS[i]/i) for i in WIDTH]
LO=[];HI=[]
for a in {F(0)}|{(y-v)/(x-u) for (x,y),(u,v) in zip(XY,XY[1:])}|{(XY[0][1]-XY[-1][1])/(XY[0][0]-XY[-1][0])}:
    if a>=0:
        LO.append((a,min(y-a*x for x,y in XY)))
        HI.append((a,max(y-a*x for x,y in XY)))


@cache
def intercepts(J,erase):
    bounds={i:min(J,i-erase)*rowlog(i-erase) for i in WIDTH}
    e=max(4,min(40,J+erase))
    slopes=[((bounds[3]-bounds[e])/(F(1,3)-F(1,e)),0),(F(0),0)]
    if e<40:slopes.append(((bounds[e]-bounds[40])/(F(1,e)-F(1,40)),0))
    extra=[('.56','1.66'),('.566','1.49'),('.551','1.653'),('.573','1.4')] if not erase else [('.08','13.7'),('.33','11.7'),('.55','9.7'),('.673','8.46'),('.69','8.30'),('.71','8.1')]
    slopes.extend((F(a),F(b)) for a,b in extra)
    return [(a,b,max(bounds[i]-a/i-b*WS[i]/i for i in WIDTH)) for a,b in slopes if a>=0 and b>=0]


def loss(j,N,e,r,u):return min(a*r+b*u+c*N for a,b,c in intercepts(j,e))


def floor_mean(j,C):
    if not j:return F(0)
    D=2**52;v=int(D*(1-C/(j*2**16)));assert 0<=v<=D
    for _ in range(16):v=v*v//D
    return F(j*v,D)


@cache
def root(q,n,count):
    den=200000
    lo=0;hi=den+1;denpow=den**n;num=q.numerator**count;dst=q.denominator**count
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**n*dst<=denpow*num:lo=mid
        else:hi=mid
    return F(lo,den)


def geometric_dual(n,h,A,g,values,z):
    if h==0:return False
    ts=range(1,len(values));B=values[0];v=[float(values[i]-B) for i in ts];w=[t*2**t for t in ts];best=None
    for num,den in [(1,5),(2,5),(3,5),(7,10),(4,5),(7,8),(11,12),(19,20),(49,50),(99,100)]:
        qr=F(num,den);qs=[1-float(qr)**t for t in ts]
        # Minimize in the bump over B. Each crossing of two incidence-price lines is a candidate.
        lines=[(0.,0.)]+[(b/k,q/k) for b,q,k in zip(v,qs,w)]
        bumps=[0.]+[(y-yy)/(s-ss) for (y,s),(yy,ss) in combinations(lines,2) if (y-yy)*(s-ss)>0]
        r=root(qr,n,2*h)
        for bump in bumps:
            delta=max(y-s*bump for y,s in lines)
            val=float(A*B)+float(A-g*r)*bump+2*h*delta
            if best is None or val<best[0]:best=(val,qr,r,bump)
    if best[0]>float(z)+1e-8:return False
    _,qr,r,bf=best;bump=F(round(bf*10**9),10**9)
    delta=max([F(0)]+[(values[t]-B-bump*(1-qr**t))/(t*2**t) for t in ts]);return A*B+(A-g*r)*bump+2*h*delta<=z


def verify_cell(m,n,N,h,x,X,y,Y,constant=F('.0745'),first=F('.00412')):
    r=m+x+F(h,2);u=y+h*WS[2]/2;Qmax=F(h,4)+X/3
    p=m*max(0,r-1)+u*max(0,r-F(1,2));t=m*max(0,max(0,r-1)**2-m+1-Qmax)+u*max(0,max(0,r-F(1,2))**2-m-Qmax)
    z=constant+first*(m+u)+F(1237,10**6)*p+F(4,10**6)*t
    if z>=1:return 'unit'
    C=h*min(2,n)*rowlog(2)+loss(n,N,False,X,Y)
    if mass(n,C)<=z:return 'direct'
    A=cut(n,z);k=max(0,n-2*h);reserve=floor_mean(k,loss(k,N,False,X,Y)) if k else F(0)
    bs=[]
    for t in range(min(h,n-1)+1):
        j=n-1-t;Cj=loss(j,N,True,X,Y)+(h-t)*min(j,2)*rowlog(2) if j else F(0)
        bs.append(mass(j,Cj,True))
    weights=[i*2**i for i in range(len(bs))];lines=list(zip(weights,bs))
    for k in {F(0)}|{(v-w)/(i-j) for (i,v),(j,w) in combinations(lines,2) if (v-w)*(i-j)>0}:
        a=max(b-j*k for j,b in lines)
        if A*a-(a-bs[0])*reserve+2*h*k<=z:return 'marked'
    if geometric_dual(n,h,A,floor_mean(n,C),bs,z):return 'geometric'
    return None


def cover(m):
    counts=Counter();depth=0
    for forced in range(1,m+1):
        n=40-forced
        for h in range(77-m):
            N=76-m-h;queue=[(F(N,40),F(N,3),F(0),WS[3]*N/3,0)]
            while queue:
                x,X,y,Y,d=queue.pop();depth=max(depth,d)
                y=max(y,*(a*x+b*N for a,b in LO));Y=min(Y,*(a*X+b*N for a,b in HI))
                if y>Y:counts['excluded']+=1;continue
                result=verify_cell(m,n,N,h,x,X,y,Y)
                if result:counts[result]+=1;continue
                assert d<32,(m,n,h,x,X,y,Y)
                if X-x>4*(Y-y):
                    v=(x+2*X)/3;queue.extend(((x,v,y,Y,d+1),(v,X,y,Y,d+1)))
                else:
                    v=(2*y+Y)/3;queue.extend(((x,X,y,v,d+1),(x,X,v,Y,d+1)))
    return dict(m=m,cells=dict(counts),depth=depth)


if __name__=='__main__':
    print(json.dumps(dict(degree=76,low=[direct(m,76,F('.0745'),F('.00412')) for m in (1,2)],
        middle=[cover(m) for m in range(10,23)]),indent=2))
