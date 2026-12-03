# Conditioning on a missed colour in binary rows at cap 77

For 40 colours and at most 76 independent uniform draws from nonempty lists, the price
$$
z=.0845+.001237P+.000004T
$$
covers the expected mark for **every list width and overlap when there are nine, 23, 24 or 25 singleton rows**. Combined with the earlier ranges, it covers every list system of degree at most **71**, and every system of degree at most 76 with 1–9 or at least 23 singleton rows. Singleton rows are counted with multiplicity. These are bounds conditional on a fixed exterior colouring. [Earlier price and domains](Cap77SplitMark.md) · [Exact arithmetic](checks/Cap77Narrow.json) · [Independent arithmetic](checks/Cap77NarrowIndependent.json)

| Singleton rows $m$ | Certified maximum number of rows, including every smaller degree |
|---|---|
| 0 | 75 |
| 1–9 | 76 |
| 10, 11, 12, 13, 14 | 75, 74, 74, 73, 72 |
| 15–20 | 71 |
| 21, 22 | 72, 73 |
| At least 23 | 76 |

Here $X$ is the number of palette colours missed. In units of $10^{-6}$, the values of $w$ at $1,\ldots,7$ are $1000000,133884,59219,31221,16503,7420,2358$, and it vanishes elsewhere. For width $s_i$ put $x_i=1/s_i$ and $y_i=w(s_i)/s_i$. The ordered payments are $P=\sum_{i\ne j}y_ix_j$ and $T=\sum_{i,j,k\text{ distinct}}y_ix_jx_k$. Rows of width two will be called binary rows.

## Following both endpoints after erasure

Let $h$ count the binary rows, $b$ count the distinct singleton colours, $n=40-b$, and $p_c$ be the probability of missing an eligible colour $c$ outside the singleton colours. Put $A=\sum_c p_c$. Conditional on missing $c$, erase it from each row and let $Y_c$ count the other missed eligible colours. With $\rho(j)=w(j+1)/(j+1)$, the marking identity gives $\mathbb Ew(X)=\sum_c p_c\mathbb E\rho(Y_c)$. The original binomial comparison uses $\phi(0)=1.866116$ and $\phi(j)=w(j)$ for $j>0$. Write $B_F(j,p)=\mathbb EF(\operatorname{Bin}(j,p))$. A dyadic test point $a$ with $B_\phi(n,a/n)\le z$ covers all $A\ge a$. [Original comparison](lean/continuation/Cap79Prefix.lean) · [Marked identity and convexity of the share](lean/continuation/Cap77MarkedMiss.lean)

Let $k_c$ count the binary rows containing $c$ and set $t_c=\min(k_c,n-1)$. Each such row halves the surviving mass, hence $p_c\le2^{-k_c}$. The sum of $k_c$ over all palette colours is $2h$. The forced peers of $c$ lie in the union of $k_c$ singleton lists after erasure. There are at most $k_c$ of them, including when some peers coincide or were already forced. Thus when $k_c<n-1$ one can track $J=n-1-k_c$ eligible labels outside those peers and $c$. When $k_c\ge n-1$ the conditional share is at most one. [Lean incidence count, erased mass, peer bound and mark inequality](lean/continuation/Cap77Narrow.lean)

Put $r=\sum_{s_i\ge2}1/s_i$, and let $N$ be an upper bound on the number of nonsingleton rows. For $t<n-1$, compute any upper bound $C_t$ for
$$
 (h-t)\min(2,J)\log 2+
 \sum_{s_i\ge3}\min(J,s_i-1)\log\frac{s_i-1}{s_i-2},\qquad J=n-1-t.
$$
The $t$ forced rows impose no loss on the tracked labels. Each remaining binary row contributes at most $\min(2,J)\log 2$. Every larger row has width at least $s_i-1$ after erasure. For a row of width $v$ the upper loss $\min(v,J)\log(v/(v-1))$ decreases with $v\ge2$. The geometric mean of the $J$ miss probabilities is at least $\exp(-C_t/J)$. The conditional binomial comparison therefore gives
$$
 B_t=B_\rho\big(J,\exp(-C_t/J)\big)\ \ge\ \mathbb E[\rho(Y_c)\mid c\text{ missed}],\qquad t=t_c.
$$
Set $B_{n-1}=1$. The probability grid in each checker rounds the binomial parameter down. [Geometric mean and conditional list bound](Cap77JointBound.md)

Choose $\alpha\ge B_0$ and $\delta\ge0$ satisfying $B_t\le\alpha+2^t t\delta$ for $1\le t\le\min(h,n-1)$. Each marked colour then costs at most $p_c\alpha+t_c\delta$. For $A\le a$ this proves
$$
                     \mathbb Ew(X)\le a\alpha+2h\delta.
$$
The Lean theorem uses the surviving assignment counts directly. An empty row makes the unnormalised comparison vacuous. Its hypotheses accept conditional binomial bounds and the affine excess for each colour. The tracked-set charge, the choice of $a,\alpha,\delta$ and the complete numerical parameter ranges in the table are proved by the argument here and the two independent arithmetic checks. [Formal theorem](lean/continuation/Cap77Narrow.lean)

## Complete parameter ranges

For $m=17,\ldots,25$ use the degree in the table and $N=d_{\max}-m$. The calculation covers $b=1,\ldots,m$, $h=0,\ldots,N$ and $h/2\le r\le h/2+(N-h)/3$. An unused row contributes zero to the reciprocal sum and the logarithmic charge. For every supported $J$, affine upper bounds on the points $(1/s,\min(J,s-1)\log((s-1)/(s-2)))$, $3\le s\le40$, including $(0,0)$, bound the larger-row charge using only $r-h/2$ and $N-h$. Original-row charges use $\min(n,s)\log(s/(s-1))$ before erasure. A lower convex support of $(1/s,w(s)/s)$ gives a floor on $u=\sum_{s_i\ge2}y_i$ and the $h$ known binary rows also give $u\ge h w(2)/2$.

On a closed interval in $r$, put $R=m+r$ and lower-bound the pair cost by $m(R-1)_++u(R-1/2)_+$. For the ordered triple, after selecting a singleton as the marked index the remaining squared reciprocals sum to at most $m-1+r/2$. After a nonsingleton they sum to at most $m+r/2$. In each case subtract the square-sum bound from the square of the remaining reciprocal sum and take the positive part. Using the appropriate endpoints gives a lower price throughout the interval. Every terminal interval pays one of the unit, original, or marked comparisons. The independent check bounds the squared reciprocals of the nonsingletons by $h/4+(r-h/2)/3$.

For $m=9,12,16$ a refined original comparison suffices at the displayed degrees. Track $40-m$ labels outside the forced colours. Bound the row loss by affine supports $a/s+b\,w(s)/s+c$ with $a,b,c\ge0$. Verifying each support against every width and the unused row gives an upper charge $ar+bu+cN$. Closed rectangles in $(r,u)$ pay the original binomial comparison. The independent checker fixes three pairs of slopes and computes the intercepts by maximizing over the row sizes. It also uses different subdivisions, a de Casteljau recurrence and a directed repeated-squaring approximation to the exponential. [Primary checker](checks/Cap77Narrow.py) · [Independent checker](checks/Cap77NarrowIndependent.py)

The binary incidence count includes both endpoints even for a single binary row. On four colours the independent checker enumerated all $15^3=3375$ ordered triples of positive rows, checking $10976$ positive marked events and the forced peers in every surviving word. A separate control exhibits a limitation of using only the geometric charge and an original-mean cutoff. Take 18 distinct singleton rows and 58 rows on the other 22 colours. The lower bound on $A$ is $1.48124\ldots$. At the admissible comparison value $A=1.9$ the original and marked upper bounds are $.59238175\ldots$ and $.58642238\ldots$, both above the price $.54825289\ldots$. This value of $A$ is a test of the interval relaxation. The actual system has its mean equal to the lower endpoint and was already covered by the wide-row result. [Independent controls](checks/Cap77NarrowIndependent.json) · [Wide-row result](Cap77JointBound.md)

For uniform colourings of the graph with the root deleted, exterior colourings are weighted by their products of row widths. At degree 76, if the conditional price holds on the remaining fibres, its inherited ordered deletion cost is $21214983803/137842000000<.153908$. The marked target is $.15635$. The uncovered fibres for this common price still include the zero-singleton case at degree 76 and some cases with 10–22 singleton rows, above their respective degree limits. The earlier width test requires a nonsingleton width below $39-m$ for any violation, and deletion of duplicate forced rows requires at least ten distinct singleton labels in the latter case. The uniform-graph theorem at cap 77 remains conditional. [Price and graph implication](Cap77JointBound.md) · [Reduction of forced rows](Cap77SplitMark.md)

Lean MCP accepted the marked-incidence theorem and rejected the one-row inequality that drops a binary endpoint. A named Reed audit accepted five declarations with zero warnings and only `propext`, `Classical.choice` and `Quot.sound`. The replay rebuilt the source dependency closure, and six kernel configurations accepted the export. Nanoda checked 15,063 declarations. [MCP application and control](checks/Cap77NarrowMCP.json) · [Named Reed audit](checks/Cap77NarrowAudit.json) · [Kernel replay](checks/Cap77NarrowKernel.json)
