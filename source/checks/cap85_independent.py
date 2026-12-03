"""Exact independent checks for the finite-support positive mark at (q,D)=(44,85).
The envelope is proved on the entire continuous mean interval by isolating
the three positive derivative roots, not by sampling the mean.
"""
from fractions import Fraction as Q
from math import comb
import json

q = 44
gamma, time, moment_time = map(Q, (".70592", "2.20405", "2.42736"))
activity, mark_bound = map(Q, ("4.624", ".16852"))
growth_cost, small_cost, rate, max_cost, prefactor = map(
    Q, (".551314", ".0342629", ".06231124", ".16329", "2.3252")
)
mark = list(map(Q, ("0", "1", ".133884", ".059219", ".031221", ".016503", ".007420", ".002358"))) + [Q(0)] * (q - 7)
major = [2 - mark[2], *mark[1:]]


def require(value, label):
    if not value:
        raise ValueError(label)


def exp_interval(x):
    """Positive Taylor expansion with a geometric bound on its tail."""
    require(0 <= x < 16, "exponential input")
    term = acc = Q(1)
    for n in range(1, 69):
        term *= x / n
        acc += term
    return acc, acc + term * x / 69 / (1 - x / 70)


def charge_interval(s):
    """Use the positive power series for -log(1-1/s)."""
    x = Q(1, s)
    terms = sum((x**i / i for i in range(1, 73)), Q(0))
    tail = x**73 / 73 / (1 - x)
    return s*s*terms - s, s*s*(terms+tail) - s


def evaluate(poly, x):
    acc = Q(0)
    for coefficient in reversed(poly):
        acc = coefficient + x * acc
    return acc


def transform(poly, l, u):
    """Coefficients of (1+y)^n P((l+uy)/(1+y))."""
    n = len(poly) - 1
    coefficients = [Q(0)]*(n+1)
    for j, value in enumerate(poly):
        for i in range(j+1):
            for k in range(n-j+1):
                coefficients[i+k] += value*comb(j,i)*l**(j-i)*u**i*comb(n-j,k)
    return coefficients


def translate(poly, l):
    return [sum(poly[j]*comb(j,k)*l**(j-k) for j in range(k,len(poly)))
            for k in range(len(poly))]


def check_envelope():
    # Put x=A/(q-A). The derivative has the sign of D below.
    h = [major[j]*comb(q,j) for j in range(8)]
    c = lambda j: h[j] if 0 <= j < len(h) else Q(0)
    derivative = [(j+1)*c(j+1) + (2*j+q*(gamma-1))*c(j) + (j-1-q)*c(j-1)
                  for j in range(9)]
    # The three disjoint brackets, as well as the signs on every gap, are exact.
    grid = 10**8
    brackets = [(Q(i,grid), Q(i+1, grid)) for i in (6246084,15205901,26923433)]
    gaps = [(Q(0),brackets[0][0],1),(brackets[0][1],brackets[1][0],-1),
            (brackets[1][1],brackets[2][0],1)]
    for l,u,sign in gaps:
        require(all(sign*v > 0 for v in transform(derivative,l,u)), "derivative signs on bounded gap")
    require(all(v < 0 for v in translate(derivative,brackets[-1][1])), "tail")
    upper = []
    for l,u in brackets:
        require(evaluate(derivative,l)*evaluate(derivative,u) < 0, "bracket sign")
        # All coefficients of H are nonnegative, and A=q x/(1+x) increases.
        peak = exp_interval(gamma*q*u/(1+u))[1]*evaluate(h,u)/(1+l)**q
        require(peak < prefactor, "peak bound")
        upper.append(float(peak))
    require(major[0] < prefactor and major[q] == 0, "endpoints")
    return upper


def audit():
    require(len(mark) == q+1 and all(0 <= w <= 1 for w in mark), "mark")
    require(all(major[s]+major[s+2]>=2*major[s+1] for s in range(q-1)), "convexity")
    require(rate * exp_interval(moment_time)[1] < gamma, "rate")
    growth_slacks, moment_slacks = [], []
    for s in range(1,q+1):
        h = charge_interval(s)[1] if s > 1 else time
        h2 = charge_interval(s)[1] if s > 1 else moment_time
        growth_slacks.append(growth_cost + (time-growth_cost)*mark[s] - h)
        moment_slacks.append(small_cost + (max_cost-small_cost)*mark[s] -
                             s*(exp_interval(rate*h2/s)[1]-1))
    require(min(growth_slacks) >= 0 and min(moment_slacks) >= 0, "local charges")
    growth = lambda d: ((1+time)*q-d-d/activity*(growth_cost+(time-growth_cost)*mark_bound))
    full = growth(85) / exp_interval(time)[1]
    subfull = growth(84) / exp_interval(time)[1]
    require(full > 0 and subfull > activity, "growth budgets")
    mixture = (1-mark_bound)*(1+small_cost/activity)**84 + mark_bound*(1+max_cost/activity)**84
    moment = prefactor*mixture / exp_interval(rate*((1+moment_time)*q-84))[0]
    require(moment < mark_bound, "moment budget")
    require(growth(85)/exp_interval(time)[0] < activity, "full-degree growth negative control")
    return {"palette": q, "cap": 85, "subfull_degree": 84,
            "growth_lower": float(subfull), "full_degree_growth_lower": float(full),
            "moment_upper": float(moment), "smallest_nonsingleton_growth_charge_slack": float(min(growth_slacks[1:])),
            "smallest_moment_charge_slack": float(min(moment_slacks)),
            "upper_bounds_at_the_three_stationary_brackets": check_envelope(),
            "prefactor": str(prefactor), "mean_interval": [0,q]}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
