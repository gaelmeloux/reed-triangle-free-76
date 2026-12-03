# Forty colours from two degree-dependent list inequalities

Let $G$ be a finite simple triangle-free graph with maximum degree at most 77. The two universal list inequalities below imply that $G$ has a proper 40-colouring. The implication is proved for the actual colouring counts of $G$. Its two list hypotheses are explicit in the Lean statement. [Graph theorem](lean/continuation/Cap77RebalancedGraph.lean#L156)

## List hypotheses

Take a finite index set $U$ of size $d$. Assign to each $i\in U$ a nonempty subset $L_i$ of a common 40-label palette. Lists may coincide or overlap arbitrarily. Draw a label independently and uniformly from each list and let $X$ count the labels never drawn. For $s_i=|L_i|$, write $x_i=1/s_i$, $y_i=w(s_i)/s_i$ and

$$
u=\sum_i y_i,\qquad P=\sum_{i\ne j}y_i x_j,\qquad
T=\sum_{i,j,k\ \mathrm{distinct}}y_i x_jx_k,\qquad
D=\frac{\prod_i(1+2x_i)}{(61/41)^{76}} .
$$

Both sums over distinct indices are ordered. The mark $w$ takes the values $1,.133884,.059219,.031221,.016503,.007420,.002358$ at $1,\dots,7$, respectively, and zero elsewhere. The hypotheses require the indicated inequality for every such family in each range. [Mark definition](lean/continuation/UpperCount.lean#L17) · [List hypotheses](lean/continuation/Cap77RebalancedGraph.lean#L16)

| Degree $d$ | Assumed upper bound on $\mathbb E w(X)$ |
| --- | --- |
| $0\le d\le75$ | $.0725+.0057u+.001237P+.000004T$ |
| $d=76$ | $.07575+.00368919u+.001237P+.000004T+D/2000$ |

At degree 76 one may prove the same upper bound separately for zero singletons and at least one singleton. A zero singleton count means every width is at least two. A zero width can occur in graph fibres and is handled separately. [Normalized endpoint](lean/continuation/Cap77RebalancedGraph.lean#L219) · [Zero-width lemma](lean/continuation/Cap77RebalancedGraph.lean#L38)

## Transfer to colourings of the graph

For an induced vertex set $S$ and a vertex $v\in S$, put $H=S-\{v\}$, $U=N_S(v)$, and $R=H-U$. Let $Z(Y)$ count the proper 40-colourings of $G[Y]$. Since $G$ is triangle-free, $U$ is independent. A proper colouring $f$ of $G[R]$ leaves each $i\in U$ a list of available labels and has exactly $M_f=\prod_i s_i(f)$ fillings to $G[H]$. Thus a fibre with a zero width has no fillings, and the unnormalised local inequality reads $0\le0$. For a positive fibre, multiplying the assumed mean inequality by $M_f$ gives its contribution to the graph mark. This also covers $U=\varnothing$, where there is one empty draw. [Fibre lemmas](lean/continuation/Cap77RebalancedGraph.lean#L31)

Write $\ell=4.1$ and $\rho=.15635$. The inherited deletion inequalities bound the sums of $u,P,T$ over proper colourings of $H$ by $Z(H)$ times $d\rho/\ell$, $d(d-1)\rho/\ell^2$, and $d(d-1)(d-2)\rho/\ell^3$, respectively. For $d=76$, expansion over all subsets of $U$ bounds the sum of $\prod_i(1+2x_i)$ by $Z(H)(1+2/\ell)^{76}=Z(H)(61/41)^{76}$. Independence makes every width constant among the fillings of a fixed $f$. Consequently $\sum_f M_fD(f)/2000\le Z(H)/2000$. The proof works directly with sums, including $Z(H)=0$. [Ordered-moment budget](lean/continuation/Cap77NarrowBudget.lean#L52) · [Product budget](Cap77Product.md) · [Weighted transfer](lean/continuation/Cap77RebalancedGraph.lean#L64)

Applying these bounds gives the following coefficients of $Z(H)$. In the first row all terms are nonnegative and nondecreasing in $d$, so the payment at 75 covers the entire range. [Exact rational proof](lean/continuation/Cap77RebalancedGraph.lean#L51) · [Exterior mark theorem](lean/continuation/Cap77RebalancedGraph.lean#L96)

| Degree | Upper bound | Remaining amount below $\rho$ |
| --- | --- | --- |
| $d\le75$ | $21549314087/137842000000$ | $2282613/137842000000$ |
| $d=76$ | $538789823198507/3446050000000000$ | $94301493/3446050000000000$ |

The second row leaves about $2.73651\times10^{-8}$. Paying only the conditional expected mark on a single exterior word would omit its multiplicity. In a separate six-vertex, three-label control with 27 exterior words and 72 fillings, the filling-weighted mean was $470971/750000$, while averaging the positive words uniformly gave $4118181/7000000$. Six other words had no filling. [Enumeration and independent rational ledger](checks/Cap77RebalancedGraphAlgebra.json) · [Reproduction script](checks/Cap77RebalancedGraphAlgebra.py)

For every $S,v$, the previously proved tangent bounds $9.205306\,Z(S)$ below by

$$
\left[(1+2.21978)40-1.000251d-\frac d{4.1}(.54978+1.66975\rho)\right]Z(H).
$$

At $d=76$ the bracket exceeds $9.205306\cdot4.1$ by $26319/410000000$. At $d=77$ the bracket is still positive, equal to $11986366603/328000000$. The positive-mark induction therefore gives $Z(S)>0$ at every degree, and gives both the factor-$4.1$ growth and the exterior mark bound when $d<77$. Applying positivity to $S=V(G)$ produces a 40-colouring. [Tangent](Cap77Growth.md) · [Unnormalised tangent](lean/continuation/Cap77RebalancedGraph.lean#L130) · [Induction](lean/continuation/Cap77RebalancedGraph.lean#L156)

## Verification scope

Lean checks the conditional graph implication, its normalized interface and the exact costs. The named Reed audit covers eight declarations with the axioms propext, Classical.choice and Quot.sound. All six kernel configurations accepted the fresh-source export and the replay of its retained terms. Nanoda checked 16,430 declarations in each run. [Named Reed audit](checks/Cap77RebalancedGraphReed.json) · [Kernel certificate](checks/Cap77RebalancedGraphKernel.json) · [Retained-term replay](checks/Cap77RebalancedGraphBundleReplay.json)

An actual theorem application checks at cap 77. Changing its sole degree hypothesis to 78 produces a type mismatch at that exact argument. The independent rational calculation checks that extending the growth estimate from degree 76 to 77 would require a further $1964644529/1640000000$ in its scaled coefficient. Discharging the input inequalities requires the separate scalar list proofs. [Application controls](checks/Cap77RebalancedGraphApplications.json) · [Graph and arithmetic controls](checks/Cap77RebalancedGraphAlgebra.json)
