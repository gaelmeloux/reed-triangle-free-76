# Forty-two colours at cap 81

Every finite simple triangle-free graph of maximum degree at most 81 admits an ordinary 42-colouring. The unrestricted order enters through the existing induction on vertex deletions. Together with the earlier caps, this gives a $q$-colouring at maximum degree at most $2q-3$ for every $q\ge42$. Reed's triangle-free bound follows at every actual maximum degree at least 80. The 38 remaining odd caps in this project are five through 79. [Graph theorem](lean/continuation/Cap81Triples.lean) · [Previous frontier](Upper83Counting.md)

## Three distinct neighbours

Use the existing small-list weight $w$, with $w(1)=1$ and $w(s)=0$ for $s=0$ and $s\ge8$. At a root, condition on the colouring outside its closed neighbourhood. The neighbours are independent, so conditional on their positive lists $L_i$, their colours are independent uniform draws. Put $s_i=|L_i|$, $x_i=1/s_i$, $y_i=w(s_i)/s_i$, $R=\sum_i x_i$ and $U=\sum_i y_i$. If $X$ counts missed colours, let $A=\mathbb E X$ and $Z=\mathbb E w(X)$. For at most 80 neighbours the conditional inequality is
$$
 Z\le .06125+.0009 P+.000054 T,\qquad
 P=\sum_{i\ne j} y_i x_j,\qquad T=\sum_{i,j,k\ {\rm distinct}}y_i x_j x_k.
$$
Both sums are ordered. For an empty row there are zero assignments and both sides of the unnormalized list law vanish. [List comparison](lean/continuation/Cap81Triples.lean) · [Exact rational check](checks/cap81_triples.py)

Take $\ell=4.3$ and $f=.1738$. The inductive assertions below full degree are that restoring a deleted vertex multiplies the number of colourings by at least $\ell$, and that its average weight under the punctured colouring law is at most $f$. Full degree requires positive growth. Under the colouring law of the graph with the root deleted, the expected contribution of a particular ordered triple is at most $f/\ell^3$. Delete the three distinct neighbours. As they are mutually nonadjacent, restoring them multiplies a fixed exterior fibre by the product of their list sizes. The three reciprocals cancel that product on positive rows. Retain the first vertex's mark in the three-deletion graph and apply its inductive moment bound. The ratio of the three-deletion count to the punctured count is at most $\ell^{-3}$. A vanished fibre contributes zero and the retained mark is nonnegative. This uses one moment estimate for each triple. [Graph-level deletion and averaging](lean/continuation/Cap81TripleStar.lean)

The corresponding pair bound is $f/\ell^2$. The full normalized moment is at most
$$
 .06125+.0009\,80\cdot79\,f/\ell^2+.000054\,80\cdot79\cdot78\,f/\ell^3
  =6873600931/39753500000<f .
$$
For growth use the cap-83 charge with $t=2.20405$ and $g=.551314$. The lower bound $((1+t)42-d-(d/\ell)(g+(t-g)f))e^{-t}$ exceeds $4.300435$ at $d=80$ and $4.168559$ at $d=81$. This closes both assertions by induction. [Exact budgets](checks/cap81_triples.json)

## The conditional estimate

The 42-trial binomial comparison uses the convex decreasing weight $\phi$, obtained by setting $\phi(0)=1.866116$ and $\phi(s)=w(s)$ on positive inputs. For any $0\le a\le A$ it gives
$$
 Z\le B(a)=\sum_{j=0}^7 {42\choose j}\phi(j)(a/42)^j(1-a/42)^{42-j}.
$$
Indeed the existing binomial theorem gives $Z\le B(A)$. Coupling independent Bernoulli trials at the two probabilities makes their sum nondecreasing, hence $B(A)\le B(a)$. This retains the value of the binomial polynomial at the mean supplied by the lists. [Binomial comparison and monotonicity](lean/continuation/Cap81Binomial.lean)

Use six tangent times $v=2.20405,2.4,2.6,2.8,3,3.2$. For each of them the charge at $s=1$ is $v$. At $s\ge2$ it is independent of the time, so $g+(v-g)w(s)$ still dominates it. Thus
$$
 (1+v)42-d-gR-(v-g)U\le e^v A.
$$
Checking the 42 positive sizes and summing also gives $d\le42R-41U$, $R\le15.71+7U$, and $R\le13.08+11.1U$. Since $x_i\le1$, first erase one index and then two to obtain $P\ge(R-1)_+U$ and $T\ge(R-2)_+P$.

Subdivide $0\le R,U\le80$ into closed rational rectangles. Use the upper corners for the losses in each tangent and $d\le\min(80,42R_{\rm hi}-41U_{\rm lo})$. The largest resulting lower bound on $A$, also bounded below by zero, gives a rational mean at which to evaluate $B$. The lower corners bound the pair and triple payments. Each leaf is either infeasible, pays at least one, or pays at least the binomial bound. The independent Python cover uses 822 leaves, decimal rounding of the coupon mean and exact rational arithmetic. Dropping the cubic term at the stated coefficients fails the six-tangent scalar deduction on 22 singleton and 58 full lists. Its remaining payment is below $.505$ while the scalar envelope is one. When the 22 singleton colours are distinct, a direct occupancy recurrence gives actual expected weight $.040456$ to six decimal places. With the same growth constants, the next odd target of 41 colours at cap 79 gives a sub-full upper estimate below $4.21061$, short of $4.3$. [Scalar certificate](lean/continuation/Cap81Scalar.lean) · [Independent box counts and control](checks/cap81_triples.json)

## Verification

A separately written exact checker splits both coordinates at once. Its 1,621 squares cover the same continuous domain and give the same rational moment bound. Lean MCP accepts the application at cap 81 and rejects the unchanged proof term at cap 82. The Reed audit returns `PROUVE-noyau` for seven declarations under Lean 4.37.0-rc1. Six kernel configurations accepted the fresh-source export. Nanoda checked 18,139 declarations with only `propext`, `Classical.choice` and `Quot.sound`. [Independent quadtree](checks/cap81_independent.py) · [Quadtree receipt](checks/cap81_independent.json) · [Applications and axiom audit](checks/cap81_triples_applications.json) · [Six-kernel replay](checks/cap81_triples_kernel.json)
