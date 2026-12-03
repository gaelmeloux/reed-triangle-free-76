"""Independent rational interval certificate for the positive-mark induction budgets."""
from fractions import Fraction as F
import json

def require(ok):
    if not ok:
        raise ValueError("inequality failed")

def exp_interval(x):
    require(0 <= x < 16)
    term = total = F(1)
    for j in range(1, 49):
        term *= x/j
        total += term
    return total, total + term*x/49/(1-x/50)

def log_ratio_upper(s):
    # log(s/(s-1)) = 2 atanh(1/(2s-1)).
    v = F(1, 2*s-1)
    return 2*(sum(v**(2*j+1)/(2*j+1) for j in range(12)) + v**25/25/(1-v*v))

def audit():
    f, z, lam = F('0.1724'), F(3,16), F('4.636')
    t, t2, gamma = F(53,24), F(243,100), F(11,16)
    g, a, big = F('0.59238'), F('0.035852'), F('0.158444')
    lo, hi = exp_interval(t2)
    # Coarsen k intervals to keep subsequent Taylor powers small.
    kl, ku = F('0.06052531'), F('0.06052534')
    require(kl <= gamma/hi <= gamma/lo <= ku)
    rate=F('0.060525')
    require(rate <= kl)
    b,u = 1-z-gamma,(1-z)**2
    C=F('2.29136')
    require(C**3 * u*u*(b+z)**5 >= b*b)
    for s in range(1, 9):
        # Bound h(s) by the log series, independently of the original certificate.
        h=s*s*log_ratio_upper(s)-s if s>1 else t
        h2=h if s>1 else t2
        require(h <= g+(t-g)*z**(s-1))
        M=s*(exp_interval(ku*h2/s)[1]-1)
        require(M <= a+(big-a)*z**(s-1))
        if s>=5:
            # Both h(s) and s(exp(k*h(s)/s)-1) decrease for s≥2.
            require(h <= g and M <= a)
    scale=g+(t-g)*f
    require(1+t-2-2*scale/lam > 0)
    require((1+big/lam)**2 <= exp_interval(rate*(t2-1))[0])
    results={}
    for q,D in [(45,87),(44,84)]:
        d=D-1
        grow=lambda e: ((1+t)*q-e-e*scale/lam)/exp_interval(t)[1]
        require(grow(d) >= lam and grow(D) > 0)
        numerator=C*((1-f)*(1+a/lam)**d+f*(1+big/lam)**d)
        moment=numerator/exp_interval(kl*((1+t2)*q-d))[0]
        paper_moment=numerator/exp_interval(rate*((1+t2)*q-d))[0]
        require(moment <= paper_moment <= f)
        results[str(q)]=dict(cap=D, growth_lower=float(grow(d)), full_growth_lower=float(grow(D)), mark_upper=float(moment), rational_rate_mark_upper=float(paper_moment))
    control=((1+t)*44-84-84*scale/lam)/exp_interval(t)[0]
    require(control < lam)
    return dict(next_odd_cap=85, subfull_growth_upper=float(control), k_interval=[str(kl),str(ku)], C_upper=str(C), bases=results)

if __name__=="__main__":
    print(json.dumps(audit(), indent=2))
