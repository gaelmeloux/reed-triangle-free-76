"""Generate rational column supports, or replay them without an LP solver."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, floor
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
SCALE = 10**9
GRID = 10**6
W = [1866116,1000000,133884,59219,31221,16503,7420,2358]+[0]*33
C = F(1,500)
SHAPE = [F(x,10**6)-C*j*(j-1) for j,x in enumerate(W[:8])]
SHAPE[0] = 2*SHAPE[1]-SHAPE[2]
for _ in range(8,41):
    SHAPE.append(2*SHAPE[-1]-SHAPE[-2])
L4, L5 = F(117783,10**6), F(64538,10**6)
PHI = [F(x,10**6) for x in W]

def binomial(n,mean,shape):
    p=mean/n
    return sum(comb(n,j)*p**j*(1-p)**(n-j)*v for j,v in enumerate(shape[:n+1]) if v)

def charge(a,b):
    r=F(a,4)+F(b,5)
    sq=F(a,16)+F(b,25)
    u=p=t=F(0)
    for n,s in ((a,4),(b,5)):
        x=F(1,s)
        mark=n*x*W[s]/10**6
        u+=mark
        p+=mark*(r-x)
        t+=mark*((r-x)**2-sq+x*x)
    return F(845,10000)-F(12,1000)+F(481,100000)*u+F(1237,10**6)*p+F(4,10**6)*t+F(3,2)**a*F(7,5)**b*F(41,61)**76/2000

def root_floor(x,n):
    low,high=0,GRID+1
    while high-low>1:
        k=(high+low)//2
        if k**n*x.denominator<=GRID**n*x.numerator:
            low=k
        else: high=k
    return F(low,GRID)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

@cache
def prob(j,k):
    return F(3,4)**j*F(4,5)**k

@cache
def factor(j,k):
    if j+k==0: return F(1)
    v=(1-F(8,9)**j*F(15,16)**k)/(j*L4+k*L5)
    if j: v=min(v,factor(j-1,k))
    if k: v=min(v,factor(j,k-1))
    return v

def plane(points,values,objective,stored):
    if stored is not None:
        coeff=list(map(lambda x:F(x,SCALE),stored))
    else:
        from scipy.optimize import linprog
        import numpy as np
        sol=linprog(-np.array(objective,dtype=float),A_ub=np.array(points,dtype=float),
                    b_ub=np.array(values,dtype=float),bounds=[(None,None)]*len(objective))
        assert sol.success,sol.message
        coeff=[F(floor(x*SCALE),SCALE) for x in sol.x]
        excess=max(dot(coeff,x)-y for x,y in zip(points,values))
        if excess>0: coeff[0]-=F(-(-excess.numerator*SCALE//excess.denominator),SCALE)
    assert all(dot(coeff,x)<=y for x,y in zip(points,values))
    return [int(v*SCALE) for v in coeff],coeff

def ceiling(a,b):
    return (a+b-1)//b

def one(a,b,rec,generating):
    price=charge(a,b)
    geom=root_floor(prob(4*a,5*b),40)
    basic=binomial(40,40*geom,PHI)
    if basic<=price: return 'geometric',price-basic
    keys=list(product(range(a+1),range(b+1)))
    col=[(1,j,k) for j,k in keys]
    ps=[prob(j,k) for j,k in keys]
    avg=(1,F(a,10),F(b,8))
    r1,base=plane(col,ps,avg,None if generating else rec['load'])
    rec['load']=r1
    lo=40*dot(base,avg)
    basic=binomial(40,lo,PHI)
    if basic<=price:return 'integral',price-basic
    left,right=floor(lo*GRID),10*GRID
    while right-left>1:
        middle=(left+right)//2
        if binomial(40,F(middle,GRID),PHI)<=price: right=middle
        else:left=middle
    hi=F(right,GRID)
    assert lo<=hi and binomial(40,hi,PHI)<=price
    keep=[x for x,q in zip(col,ps) if q-dot(base,x)<=hi-lo]
    m4=max(x[1] for x in keep);m5=max(x[2] for x in keep)
    mall=max(x[1]+x[2] for x in keep)
    t=max(ceiling(a,1+4*(m4-1)) if a else 0,ceiling(b,1+5*(m5-1)) if b else 0,
          ceiling(a+b,1+5*(mall-1)))
    n=40-t
    assert 0<=lo<=hi<=n
    value=binomial(n,lo,PHI)
    if value<=price:return 'matching',price-value
    mu=(lo+hi)/80
    v=7*mu/10
    eta=F(5,4)
    values=[]; points=[]
    for _,j,k in keep:
        p=prob(j,k);h=factor(j,k)
        # Sum this separable lower bound over ordered pairs in each row.
        loss=(3*j*L4+4*k*L5)*(h*p*mu+v*(p-mu)-
                                (eta*(h*p-v)**2+(p-mu)**2/eta)/2)
        points.append((1,j,k,p));values.append(p*p+loss)
    r2,dual=plane(points,values,(*avg,mu),None if generating else rec['loss'])
    rec['loss']=r2
    def bound(A):
        return binomial(n,A,SHAPE)+C*(A*A-40*dot(dual,(*avg,A/40)))
    gap=price-max(bound(lo),bound(hi))
    assert gap>0,(a,b,t,float(gap))
    return 'pair',gap

def main(generate):
    cert_path=HERE/'Cap77RowBalancePlanes.json'
    table={} if generate else json.loads(cert_path.read_text())
    assert all(SHAPE[i+1]-SHAPE[i]<=SHAPE[i+2]-SHAPE[i+1] for i in range(39))
    assert all((F(W[i],10**6) if i else F(0))<=SHAPE[i]+C*i*(i-1) for i in range(41))
    totals={}; least=F(1); worst=None
    for d in range(77):
        for a in range(d+1):
            key=f'{a},{d-a}'
            rec=table.get(key,{})
            method,gap=one(a,d-a,rec,generate)
            if rec:table[key]=rec
            totals[method]=totals.get(method,0)+1
            if gap<least:least=gap;worst=(a,d-a,method)
    if generate:cert_path.write_text(json.dumps(table,separators=(',',':'),sort_keys=True)+'\n')
    report={'profiles':sum(totals.values()),'methods':totals,'worst':worst,'minimum_margin':str(least),
            'minimum_margin_decimal':float(least),'shift':'-.012+.00481U'}
    (HERE/'Cap77RowBalance.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--generate',action='store_true')
    main(ap.parse_args().generate)
