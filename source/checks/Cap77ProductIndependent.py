"""Independent rational enclosure for the zero-singleton comparison at cap 77."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod
import json

W = [F(v, 10**6) for v in [0, 1000000, 133884, 59219, 31221, 16503, 7420, 2358]]
phi = [2-W[2], *W[1:]]
W.extend([F(0)]*33)
chart = Counter()
scale = 2**20
normalizer = F(61,41)**76
common_graph = F(845,10000) + F(1237,10**6)*76*75*F('.15635')/F('4.1')**2 + F(4,10**6)*76*75*74*F('.15635')/F('4.1')**3

def ceil(x):
    return -((-x.numerator)//x.denominator)

def verify_widths():
    for s in range(2,41):
        x = F(1,s)
        y = W[s]*x
        # -log(1-x)/x, with the rest of the positive series bounded geometrically.
        loss = sum(x**k/(k+1) for k in range(20)) + x**20/(21*(1-x))
        assert loss <= min(1+F('.551314')*x+F('1.652736')*y, 40*(1+F(1,78))*x)
        assert F('.143213')*x-F('.027998') <= y <= F('.133884')*x
    assert F('.143213')/3-F('.027998') == W[3]/3
    assert F('.143213')/4-F('.027998') == W[4]/4

@lru_cache(None)
def bernstein(tick):
    # Lower-bound exp(-tick/(2048*40)) via the reciprocal of a Taylor upper
    # bound for exp(x), then round downward before evaluating the polynomial.
    x=F(tick, 2048*40*8)
    assert 0 <= x < 1
    upper = sum(x**k/factorial(k) for k in range(9)) + x**9/(factorial(9)*(1-x/10))
    p = (scale/upper**8).__floor__()
    return sum(w*comb(40,k)*p**k*(scale-p)**(40-k) for k,w in enumerate(phi))/scale**40

def check_slab(lo,hi,depth=0):
    # A fixed r partition and equal-width strips in u differ from the Lean bisection.
    bottom = max(F(0), F('.143213')*lo - F('.027998')*76)
    top = F('.133884')*hi
    count = 16*2**min(depth,5)
    for j in range(count):
        u = bottom + (top-bottom)*j/count
        v = bottom + (top-bottom)*(j+1)/count
        pair = u*max(F(0),lo-F(1,2))
        triple = pair*max(F(0),lo-1)
        price = F('.0845') + F('.001237')*pair + F('.000004')*triple
        price += F(2**int(2*lo),2000)/normalizer
        if price >= 1:
            continue
        loss = min(76+F('.551314')*hi+F('1.652736')*v, 40*(1+F(1,78))*hi)
        if bernstein(ceil(2048*loss)) > price:
            assert depth < 12, (lo,hi,u,v)
            middle = (lo+hi)/2
            check_slab(lo,middle,depth+1)
            check_slab(middle,hi,depth+1)
            return
    chart[depth] += 1

def controls():
    # Removing the restriction x<=1/2 fails for a deterministic row.
    assert 1+2*F(1) < 2**2
    # The star with one neighbour and two exterior leaves has 40 positive
    # equal-leaf and 40*39 distinct-leaf exterior words at q=40.
    fibres = [(40,39),(40*39,38)]
    weighted = sum(n*s*(1+F(2,s)) for n,s in fibres)/sum(n*s for n,s in fibres)
    flat = sum(n*(1+F(2,s)) for n,s in fibres)/sum(n for n,s in fibres)
    assert weighted != flat
    assert weighted == 1+F(2*40,39**2)
    # First moments alone allow a common random choice of all reciprocal widths.
    mixed_prob = (F(10,41)-F(1,40))/(1-F(1,40))
    assert mixed_prob + (1-mixed_prob)/40 == F(10,41)
    assert mixed_prob*3**76 + (1-mixed_prob)*(1+F(2,40))**76 > normalizer
    return dict(exterior_weighted=str(weighted),flat_exterior=str(flat),
                singleton_product_control="3 < 4",first_moment_only="fails")

if __name__=='__main__':
    verify_widths()
    for k in range(76):
        check_slab(F(k,2),F(k+1,2))
    assert common_graph == F(21214983803,137842000000)
    assert common_graph+F(1,2000) < F('.154408') < F('.15635')
    print(json.dumps(dict(palette=40,maximum_degree=76,widths=list(range(2,41)),
        allowed_singletons=0,all_overlaps=True,cover_interval=["0","38"],
        slabs_by_refinement=chart,checked_strips=sum(16*2**min(k,5)*n for k,n in chart.items()),
        graph_cost=str(common_graph+F(1,2000)),remaining_allowance=str(F('.15635')-common_graph-F(1,2000)),
        controls=controls()),indent=2))
