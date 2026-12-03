"""Independent exact verifier for compressed 4/5 mixtures and small unequal lists."""
from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import combinations,product
from math import comb, floor, prod
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
W=(1866116,1000000,133884,59219,31221,16503,7420,2358)
def price(a,b):
    widths=[4]*a+[5]*b
    # Explicitly fix the distinguished row and use its remaining multiplicities.
    pair=triple=mark=R(0)
    for s,m in ((4,a),(5,b)):
        if not m:continue
        v=m*R(W[s],10**6*s)
        x=a-(s==4);y=b-(s==5);mark+=v
        pair+=v*(R(x,4)+R(y,5))
        triple+=v*(R(x*(x-1),16)+R(2*x*y,20)+R(y*(y-1),25))
    return R(725,10000)+R(481,100000)*mark+R(1237,10**6)*pair+R(4,10**6)*triple+prod(1+R(2,u) for u in widths)*R(41,61)**76/2000

def payoff(j,kind):
    if kind=='bin':return R(W[j],10**6) if j<len(W) else R(0)
    if j==0:return 2*payoff(1,kind)-payoff(2,kind)
    if j>7:return payoff(7,kind)+(j-7)*(payoff(7,kind)-payoff(6,kind))
    return R(W[j],10**6)-R(j*(j-1),500)

@cache
def coefficients(n,kind):
    c=[payoff(i,kind) for i in range(n+1)]
    result=[]
    for k in range(n+1):
        result.append(comb(n,k)*c[0]);c=[b-a for a,b in zip(c,c[1:])]
    return result

def binom(n,mean,kind):
    p=mean/n; c=coefficients(n,kind);t=R(0)
    for x in reversed(c):t=t*p+x
    return t

@cache
def miss(i,k):return R(3,4)**i*R(4,5)**k

@cache
def atten(i,k):
    a,b=R(117783,10**6),R(64538,10**6)
    return min([R(1)]+[(1-R(8,9)**x*R(15,16)**y)/(a*x+b*y)
                     for x in range(i+1) for y in range(k+1) if x+y])

def grid_root(x):
    # Direction down certified by powers, with a different grid from the generator.
    prec=2**21;m=floor(float(x)**(1/40)*prec)
    while (m+1)**40*x.denominator<=prec**40*x.numerator:m+=1
    while m**40*x.denominator>prec**40*x.numerator:m-=1
    return R(m,prec)

def profiles():
    table=json.loads((HERE/'Cap77RowBalancePlanes.json').read_text())
    verdict=Counter()
    for d in range(77):
        for a in range(d+1):
            b=d-a;z=price(a,b)
            rec=table.get(f'{a},{b}')
            if rec is None:
                assert binom(40,40*grid_root(miss(4*a,5*b)),'bin')<=z
                verdict['geometric']+=1;continue
            v,x,y=[R(i,10**9) for i in rec['load']]
            A0=40*v+4*a*x+5*b*y
            vals=[]
            for i in range(a+1):
                for k in range(b+1):
                    p=miss(i,k);gap=p-v-i*x-k*y;assert gap>=0
                    vals.append((i,k,p,gap))
            if binom(40,A0,'bin')<=z:verdict['incidence']+=1;continue
            # Find the first admissible millionth by a float locator and exact corrections.
            left,right=float(A0),10.
            for _ in range(42):
                middle=(left+right)/2;p=middle/40
                v0=sum(W[j]*comb(40,j)*p**j*(1-p)**(40-j) for j in range(8))/10**6
                if v0<=float(z):right=middle
                else:left=middle
            cap=floor(right*10**6)
            while binom(40,R(cap,10**6),'bin')>z:cap+=1
            while binom(40,R(cap-1,10**6),'bin')<=z:cap-=1
            A1=R(cap,10**6)
            keep=[(i,k,p) for i,k,p,gap in vals if gap<=A1-A0]
            max4=max(i for i,k,p in keep);max5=max(k for i,k,p in keep)
            mx=max(i+k for i,k,p in keep)
            # For each maximal matching consider the number of rows it can dominate.
            t=next(t for t in range(41) if (not a or t*(1+4*(max4-1))>=a) and
                   (not b or t*(1+5*(max5-1))>=b) and t*(1+5*(mx-1))>=d)
            n=40-t
            assert 0<=A0<=A1<=n
            if binom(n,A0,'bin')<=z:verdict['disjoint']+=1;continue
            A,B,C,D=[R(i,10**9) for i in rec['loss']]
            mu=(A0+A1)/80
            v=7*mu/10
            for i,k,p in keep:
                u=atten(i,k)*p
                weight=(3*i*117783+4*k*64538)*R(1,10**6)
                onediag=(u*mu+v*p-v*mu)-R(5,8)*(u-v)**2-R(2,5)*(p-mu)**2
                assert A+B*i+C*k+D*p<=p*p+weight*onediag
            for mean in (A0,A1):
                m2=mean*mean-40*A-4*a*B-5*b*C-D*mean
                assert binom(n,mean,'poly')+m2/500<=z
            verdict['second']+=1
    return dict(verdict)

def poisson(values):
    v=[R(1)]
    for p in values:
        w=[R(0)]*(len(v)+1)
        for j,x in enumerate(v):w[j]+=x*(1-p);w[j+1]+=x*p
        v=w
    return v

def small():
    # All nonempty three-row lists on four labels; test a maximum disjoint selection.
    sets=[tuple(i for i in range(4) if mask>>i&1) for mask in range(1,16)]
    counts=Counter()
    for rows in combinations(range(15+3-1),3):
        inds=[j-i for i,j in enumerate(rows)]
        L=[sets[k] for k in inds]
        choices=list(product(*L))
        actual=Counter(4-len(set(word)) for word in choices)
        Rset=next(S for t in range(3,0,-1) for S in combinations(range(3),t)
                  if len(set(y for i in S for y in L[i]))==sum(len(L[i]) for i in S))
        prefix=[L[i]for i in range(3) if i not in Rset]
        suffix=[L[i]for i in Rset]; draws=list(product(*suffix))
        pp=[prod(1-R(c in row,len(row)) for row in prefix) for c in range(4)]
        ref=[R(0)]*5
        for word in draws:
            for j,p in enumerate(poisson([pp[c] for c in range(4) if c not in word])):
                ref[j]+=p/len(draws)
        n=4-len(Rset)
        assert sum(ref[n+1:])==0
        mean=sum(j*p for j,p in enumerate(ref))
        assert mean==sum(j*c for j,c in actual.items())/R(len(choices))
        comp=poisson([mean/n]*n) if n else [R(1)]
        for h in range(1,5):
            raw=sum(max(h-j,0)*m for j,m in actual.items())/R(len(choices))
            mid=sum(max(h-j,0)*m for j,m in enumerate(ref))
            end=sum(max(h-j,0)*m for j,m in enumerate(comp))
            assert raw<=mid<=end
        counts['systems']+=1
        if any(len({pp[c]for c in row})>1 for row in suffix):counts['unequal_retained_marginals']+=1
        if len(Rset)>1:counts['multiple_disjoint_rows']+=1
    # Three identical full four-colour rows can miss three colours. Pretending
    # two of those rows are disjoint would give a binomial supported on 0..2.
    all_words=list(product(range(4),repeat=3))
    killed=sum(4-len(set(w))==3 for w in all_words)
    a=sum(4-len(set(w)) for w in all_words)/R(len(all_words))
    true_stop=sum(max(2-(4-len(set(w))),0) for w in all_words)/R(len(all_words))
    assert a<2 and true_stop > 2-a and killed==4
    counts["overlap_control_excess"]=str(true_stop-(2-a))
    return dict(counts)

if __name__=='__main__':
    out={'profiles':profiles(),'four_label_tests':small()}
    (HERE/'Cap77RowBalanceIndependent.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
