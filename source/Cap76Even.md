# Forty colours at maximum degree 76

Every finite simple triangle-free graph of maximum degree at most **76** is 40-colourable. This settles Reed's bound at actual maximum degree 76. At actual degree 75 the conjectured bound is 39, and at degree 77 it is 40. Both odd caps remain open. [Unconditional Lean graph theorem](lean/continuation/Cap76Even.lean)

## The gain from singleton lists

Delete the root. Conditional on an exterior colouring beyond its closed neighbourhood, the root's neighbours make independent uniform draws from their available lists. Put $s_i=|L_i|$, $x_i=1/s_i$, $y_i=w(s_i)/s_i$, $R=\sum_i x_i$ and $U=\sum_i y_i$. The inherited weight takes the values $1,.133884,.059219,.031221,.016503,.007420,.002358$ on sizes one through seven and zero elsewhere. Write $X$ for the number of missed colours, $A=\mathbb EX$ and $Z=\mathbb Ew(X)$. A fibre with an empty row contributes zero assignments.

For $d\le75$ nonempty rows the conditional estimate is
$$Z\le .067+.001025P+.0000545T,$$
where $P=\sum_{i\ne j}y_i x_j$ and $T=\sum_{i,j,k\ \mathrm{distinct}}y_i x_j x_k$. If there are $m\le40$ singleton rows, choose $40-m$ labels outside their union. This works even when singleton rows repeat a label. In the exponential tangent one may use
$$d_* = \min\{d,\,m+(40-m)(R-m)\}.$$
Indeed each nonsingleton row exposes at most $40-m$ of the selected labels, and its usual charge is still valid. Applying both the unrestricted tangent and the one on these selected labels gives
$$
 e^t A\ge (1+t)40-d_*- .551314 R-(t-.551314)U.
$$
If $m>40$, singleton terms alone make the payment exceed one. [Singleton tangent](lean/continuation/Cap79Singletons.lean) · [List law](lean/continuation/Cap76Even.lean)

The size inequalities give $U\le .134R+.866m$, $d\le40R-39U$, $R\le14.66+7U$ and $R\le12.26+11.1U$. Use six tangent times from $2.20405$ to $3.2$. For every lower bound $a$ on $A$, the convex comparison bounds $Z$ by the expectation of $\phi(\mathrm{Bin}(40,a/40))$, with $\phi(0)=1.866116$ and $\phi(j)=w(j)$ on positive arguments. At the other side of the inequality, $P\ge(R-1)_+ U$ and $T\ge(R-2)_+ P$. Closed rational boxes in $R,U$ give the claimed price. Two independent Python computations closed 1,684 and 1,026 boxes, using different subdivisions and rational mean grids. The Lean certificate checks its own subdivision. [Lean scalar proof](lean/continuation/Cap76Cover.lean) · [First rational check](checks/Cap76Even.json) · [Second rational check](checks/Cap76EvenIndependent.json)

## Restoring vertices under the uniform colouring law

Use activity $\ell=4.15$ and marked budget $f=.187$. Every exterior state is counted with its actual number of neighbour fillings. In each ordered deletion term the reciprocals cancel the extension multiplicities of the selected neighbours. Their independence in the graph follows from triangle-freeness. The weight remaining at the first neighbour is controlled by the smaller-graph induction. Thus the expected terms for a specified pair and triple are at most $f/\ell^2$ and $f/\ell^3$, respectively. At degree 75 the resulting total mark bound is
$$.067+.001025(75)(74)f/\ell^2+.0000545(75)(74)(73)f/\ell^3
=1066604543/5717870000<.187.$$
At $t=2.20405$ the growth expression
$$\big((1+t)40-d-(d/\ell)(.551314+(t-.551314)f)\big)e^{-t}$$
exceeds $4.150799$ for $d\le75$ and $4.017564$ at $d=76$. At full degree the induction requires positive growth. Raising the cap to 77 would require growth $4.15$ at degree 76, where this expression is below $4.017566$. [Graph induction](lean/continuation/Cap81TripleStar.lean) · [Exact numerical controls](checks/Cap76EvenIndependent.json)

Lean MCP checked the graph source and its application to an arbitrary finite graph at cap 76. Replacing the cap hypothesis by 77 rejects that application. The named Reed audit accepted the coupon comparison, scalar cover, list law and graph theorem with the standard three axioms. Nanoda independently checked all 18,369 declarations in their exported proof closure, and con-ron accepted the same export. The optional six-configuration run was stopped after these two independent acceptances. [Lean MCP applications](checks/Cap76EvenMCP.json) · [Named axiom audit](checks/Cap76EvenAudit.json) · [Kernel replay](checks/Cap76EvenKernel.json)
