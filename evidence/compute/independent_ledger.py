"""Fresh independently transcribed cap selection and rational ledger audit."""
from fractions import Fraction as Q
from math import comb, prod
import json
M=Q(3127,20000)
ell=Q(41,10)
q=40
w=[Q(i,10**6) for i in [0,1000000,133884,59219,31221,16503,7420,2358]+[0]*33]
phi=w.copy(); phi[0]=Q(1866116,10**6)
share=[w[j]/j for j in range(1,len(w))]
assert all(k>=0 for k in w)
for payoff in [phi,share]:
    assert all(x>=y for x,y in zip(payoff,payoff[1:]))
    assert all(x+z>=2*y for x,y,z in zip(payoff,payoff[1:],payoff[2:]))
cost75=lambda d: Q(725,10000)+sum(a*M*prod(range(d-k+1,d+1))/ell**k
   for k,a in enumerate((Q(57,10000),Q(1237,10**6),Q(4,10**6)),1))
c75=cost75(75)
cost76=lambda m1: Q(7575,10**5)+sum(a*M*prod(range(77-k,77))/ell**k
   for k,a in enumerate((m1,Q(1237,10**6),Q(4,10**6)),1))+Q(1,2000)
c76=cost76(Q(368919,10**8))
c76_bad=cost76(Q(368920,10**8))
assert all(cost75(d)<=c75<M for d in range(76))
assert c76<M<c76_bad
growth=lambda d: ((1+Q(221978,100000))*40-Q(1000251,10**6)*d-
                  (Q(54978,100000)+Q(166975,100000)*M)*d/ell)/Q(9205306,10**6)
assert ell<growth(76) and 0<growth(77)<ell
ranges=[(d,m,b) for d in range(77) for m in range(d+1)
        for b in (range(1,min(40,m)+1) if m else [0])]
assert len(ranges)==67717
exact_positive=[(m,b,h) for m in range(10,23) for b in range(1,m+1) for h in range(77-m)]
assert len(exact_positive)==12506
small_degree_local=[(d,m) for d in range(76) for m in range(d+1)]
assert all(d<=75 and (m in {0,1,2,11,12,13,14} or 15<=m<=22 or 3<=m<=10 or 23<=m)
           for d,m in small_degree_local)
old_max={**dict.fromkeys(range(1,10),76),**dict.fromkeys(range(23,77),76),10:75}
assert all(old_max[m]>=75 for m in set(range(76))-{0,1,2,11,12,13,14}-set(range(15,23)))
assert all(old_max[m]>=76 for m in set(range(77))-{0,1,2}-set(range(10,23)))
assert all(Q(725,10000)+Q(57,10000)*m>=Q(845,10000) for m in range(3,77))
assert all(Q(7575,10**5)+Q(368919,10**8)*m>=Q(845,10000) for m in range(3,77))
assert Q(845,10000)+Q(1237,10**6)*27*26+Q(4,10**6)*27*26*25>1
suffix=[(d,d//2+2,2*(d//2+2)-3) for d in range(76,144)]
assert all(d<=cap and cap%2 and cap-d in (0,1) for d,q,cap in suffix)
assert suffix[0]==(76,40,77) and suffix[2]==(78,41,79) and suffix[10]==(86,45,87)
assert comb(79,3)==79079
print(json.dumps({"degree_75_cost":str(c75), "degree_76_cost":str(c76),
 "degree_76_exact_slack":str(M-c76), "rounded_coefficient_countercontrol_excess":str(c76_bad-M),
 "degree_76_growth_lower":str(growth(76)), "degree_77_growth_lower":str(growth(77)),
 "degree_m_b_triples":len(ranges), "middle_m_b_h_triples":len(exact_positive),"no_singleton_histogram_count_triples":comb(79,3),
 "first_six_odd_caps":[[q,2*q-3] for q in range(40,46)]},indent=2))
