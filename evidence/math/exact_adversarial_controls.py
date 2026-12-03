from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod
import json
import random

W = [0,1000000,133884,59219,31221,16503,7420,2358] + [0]*33
GEN = random.Random(7702026)

@lru_cache(None)
def coverage_count(width, draws):
    # Number of words on width labels using each possible number of labels.
    if not draws: return (1,) + (0,)*width
    old = coverage_count(width, draws-1)
    return tuple(old[k]*k + (old[k-1]*(width-k+1) if k else 0)
                 for k in range(width+1))

def group_check(singleton_rows, blocks):
    # Disjoint blocks of previously unforced labels, each having full-list repeated draws.
    total = sum(v for s,v in blocks) + singleton_rows
    poly = [1]
    denom = 1
    xs = [F(1)] * singleton_rows
    ys = [F(1)] * singleton_rows
    for s,k in blocks:
        new = [0]*(len(poly)+s)
        for i,v in enumerate(poly):
            for j,u in enumerate(coverage_count(s,k)): new[i+j] += v*u
        poly = new
        denom *= s**k
        xs.extend([F(1,s)]*k)
        ys.extend([F(W[s],10**6*s)]*k)
    assert sum(poly) == denom
    eligible = sum(s for s,_ in blocks)
    expect = F(sum(v*W[eligible-i] for i,v in enumerate(poly)), 10**6*denom)
    R = sum(xs)
    J = sum(x*x for x in xs)
    U = sum(ys)
    P = sum(y*(R-x) for x,y in zip(xs,ys))
    T = sum(y*((R-x)**2-(J-x*x)) for x,y in zip(xs,ys))
    if total < 76:
        c,b,p = F('.0725'),F('.0057'),0
    else:
        c,b = F('.07575'),F('.00368919')
        p = prod(1+2*x for x in xs)/F(61,41)**76/2000
    price = c+b*U+F('.001237')*P+F('.000004')*T+p
    assert expect <= price, (singleton_rows,blocks,expect,price)
    return price-expect

def coin_distributions(params):
    d=[F(1)]
    for p in params:
        new=[F(0)]*(len(d)+1)
        for i,prob in enumerate(d): new[i]+=prob*(1-p);new[i+1]+=prob*p
        d=new
    return d

def bounded_stop_loss(d, test):
    return sum(p*max(j-test,0) for j,p in enumerate(d))

def small_check():
    cols = list(range(4))
    all_rows = [tuple(c for c in cols if mask>>c&1) for mask in range(1,16)]
    supported=0
    for rows in combinations_with_replacement(all_rows,3):
        expect = Counter(4-len(set(g)) for g in product(*rows))
        den=prod(map(len,rows))
        expect=[F(expect[i],den) for i in range(5)]
        masses=[prod((1-F(c in row,len(row)) for row in rows), start=F(1)) for c in cols]
        lean_full = coin_distributions(masses)
        mean = sum(masses)
        assert sum(i*p for i,p in enumerate(expect)) == mean
        equal = coin_distributions([mean/3]*3)
        for restart in range(3):
            selected=rows[restart]
            rest=rows[:restart]+rows[restart+1:]
            reference=[F(0)]*5
            marg=[prod((1-F(c in row,len(row)) for row in rest),start=F(1)) for c in cols]
            for draw in selected:
                pr=coin_distributions([marg[c] for c in cols if c!=draw])
                for i,p in enumerate(pr):reference[i]+=p/len(selected)
            for k in range(5):
                assert bounded_stop_loss(expect,k) <= bounded_stop_loss(lean_full,k)
                assert bounded_stop_loss(expect,k) <= bounded_stop_loss(reference,k) <= bounded_stop_loss(equal,k)
        supported+=1
    return supported

def run():
    worst={}
    for d in (0,1,37,38,64,65,66,74,75,76):
        for m in set([0,min(1,d),min(2,d),min(27,d),min(76,d)] + list(range(min(10,d),min(25,d)+1))):
            for _ in range(8):
                size=40-GEN.randrange(min(m,40)+1)
                if m and size==40: size-=1
                remain=d-m
                if size<2 and remain: continue
                draws=[]
                widths=[]
                while size:
                    take=min(size,GEN.randrange(2, min(size,40)+1) if size>2 and GEN.random()<.5 else size)
                    if size-take==1: take+=1
                    widths.append(take)
                    size-=take
                if not widths and remain:continue
                for j in range(len(widths)):
                    take=remain if j+1==len(widths) else GEN.randrange(remain+1)
                    draws.append(take)
                    remain-=take
                blocks=tuple(zip(widths,draws))
                if any(s==1 and k for s,k in blocks): continue
                margin=group_check(m,blocks)
                if d not in worst or margin<worst[d]: worst[d]=margin
    # Deliberately test disjoint 10-colour clumps in the known troublesome 20-singleton cell.
    adversarial=[group_check(20,((10,27),(10,28))),group_check(20,((10,28),(10,28)))]
    print(json.dumps({"small_retained_row_cases":small_check(),"minimum_sampled_margin_by_degree":{d:str(v) for d,v in worst.items()},"disjoint_ten_colour_adversarial_margin":[str(v) for v in adversarial]},indent=2))

if __name__ == "__main__":run()
