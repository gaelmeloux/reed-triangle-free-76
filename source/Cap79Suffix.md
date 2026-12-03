# Forty-one colours at cap 79

Every finite simple triangle-free graph of maximum degree at most 79 is 41-colourable. The new estimate exposes four neighbour colours after applying a binomial comparison to the other neighbours. A single remaining vertex can hit at most one of the colours that the earlier draws missed. Retaining that restriction is enough for the graph induction at 41 colours. [Exact arithmetic](checks/cap79_suffix.py) · [Previous pair and triple induction](lean/continuation/Cap81TripleStar.lean)

## Four deferred draws

Use the weight $w$ of the cap-81 proof. On sizes 1 through 7 its successive values are $1,.133884,.059219,.031221,.016503,.007420,.002358$. Set it to zero elsewhere. Fix $d\le78$ independent uniform draws from nonempty lists on 41 colours. Let $X$ count their missed colours. For list $i$ put $x_i=1/s_i$ and $y_i=w(s_i)/s_i$, where $s_i$ is its size. Then
$$
 \mathbb E w(X)\le .0709+.001102\sum_{i\ne j} y_i x_j
      +.0000325\sum_{i,j,k\ {\rm distinct}} y_i x_j x_k.
$$
The sums use ordered indices. An empty list gives zero assignments on both sides of the unnormalised version.

There are $m$ singleton rows and $N=d-m$ other rows. If $m\ge24$, the singleton terms alone make the right side exceed one. Otherwise choose $n=41-m$ labels outside the union of the singleton lists. This is possible even when some singletons coincide. Give a count of zero the enlarged mark $\psi(0)=1$ and put $\psi(j)=w(j)$ for $j\ge1$. If $j$ tracked labels are missed, the true mark is at most $\psi(j)$ by monotonicity.

Reserve the four largest nonsingleton rows when $N\ge4$. Write $r=\sum_{s_i\ge2}x_i$ and $u=\sum_{s_i\ge2}y_i$. Every reserved size is at least
$$
 v=\max\left(2,\left\lceil\frac{N-3}{r-3/41}\right\rceil\right).
$$
Indeed, if the fourth largest size is $t$, then at least $N-3$ sizes are at most $t$ and the three others contribute at least $3/41$ to $r$. Conditional on any prior choices and $j$ tracked labels still missed, a reserved draw hits one of those labels with probability at most $p_j=\min(1,j/v)$. For any decreasing continuation value $F$, its conditional expectation is therefore at most
$$
 (D_vF)(j)=(1-p_j)F(j)+p_j F(j-1).
$$
Set $(D_vF)(0)=F(0)$. The operator preserves decrease because its output at $j$ lies between $F(j)$ and $F(j-1)$. Four successive conditionings give $D_v^4\psi$. A second bound uses no reserved rows and continuation $\psi$.

In each case take a decreasing convex majorant $G$ of the chosen continuation on $0,\ldots,n$. The checker constructs one backwards, raising $G(j)$ if necessary to $2G(j+1)-G(j+2)$. The continuation vanishes by $j=12$, and here $n\ge18$, so this majorant extends constantly at zero beyond $n$. With repeated singleton colours the full prefix can miss more than $n$ labels. The binomial comparison uses only the chosen $n$ labels.

For the prefix let $A$ be the expected number of missed tracked labels. Drawing outside the tracked set leaves their count unchanged. The convex coupon comparison applies to this set. To see this, split each row into independent hit coins on the tracked labels with the same marginal probabilities. Conditional on the other rows, the original row hits zero or one of the still-missed labels. The chord inequality for the convex test bounds this row by the split one with the same expected number of hits. After all replacements the miss indicators are independent. Averaging their Bernoulli parameters in pairs increases the convex expectation, giving the binomial upper bound $\mathbb E G(\mathrm{Bin}(n,A/n))$. Since $G$ decreases, a lower bound on $A/n$ suffices. [Convex comparison proof](UpperCount.md) · [Four-draw operation](lean/continuation/Cap79Suffix.lean)

For $h=0$ or $4$, let $I$ be the prefix of $N-h$ nonsingletons and put
$$
 C=\sum_{i\in I}\min(n,s_i)\log\frac{s_i}{s_i-1}.
$$
The average of the miss probabilities over the tracked labels is at least their geometric mean, hence $A/n\ge e^{-C/n}$. With $r'=r-h/41$, $g=.551314$ and $t=2.20405$, two upper bounds on $C$ are
$$
 N-h+g r'+(t-g)u,\qquad n\left(1+\frac1{2(n-1)}\right)r'.
$$
For the first, the existing finite size charge bounds $s^2\log(s/(s-1))-s$ by $g+(t-g)w(s)$. For the second, $\log(s/(s-1))\le (1+1/(2(s-1)))/s$ by its power series. If $s\ge n$, replace $s-1$ in the correction by $n-1$. If $s\le n$, use that $s+s/(2(s-1))$ is increasing on the integers $s\ge2$.

## The exact profile cover

Put $R=m+r$, $U=m+u$. The ordered pair sum is $P=RU-\sum y_i x_i$. The triple sum is
$$
 T=U(R^2-\sum x_i^2)-2R\sum y_i x_i+2\sum y_i x_i^2 .
$$
Nonsingleton reciprocals are at most $1/2$. Thus $\sum x_i^2\le m+r/2$, $\sum y_i x_i\le m+u/2$, and $\sum y_i x_i^2\ge m$. The factor $R^2-\sum x_i^2$ is nonnegative. For $N>0$ the point $(r/N,u/N)$ lies in the convex hull of the forty points $(1/s,w(s)/s)$, $2\le s\le41$. The lower edges run through $s=41,8,7,6,5,4,3,2$ and the upper edge joins 41 to 2. The checker verifies these inequalities individually at all forty sizes.

For every integer $0\le m<24$, $0\le N\le78-m$, bisect closed rectangles in $r,u$. At each leaf evaluate the smaller prefix charge bound at the upper corners and round it upwards. The fifth Taylor polynomial for $e^{-x}$ at $x=C/(16n)$, truncated below at zero and raised to the sixteenth power, gives a lower bound on the binomial parameter. Round it down to a multiple of $1/65536$. The upper corner of $r$ gives a valid integer lower bound for the fourth largest row size. Exact binomial sums and lower bounds on $P,T$ certify the leaf as soon as either continuation is paid for. Across 1,620 integer domains, 2,922 leaves used the prefix alone, 270 used four deferred draws, and 280 used the unit mark bound. The maximum bisection depth was 13. [Exact cover and strict control](checks/cap79_suffix.json)

A second exact checker groups several degrees in one rectangle, estimates the moments separately after erasing a singleton or a nonsingleton, and bounds survival using positive exponential-tail estimates. Its 917 leaves include 182 using four deferred draws, at maximum depth 19. [Independent checker](checks/cap79_suffix_independent.py) · [Independent receipt](checks/cap79_suffix_independent.json)

For a control take 17 distinct singleton colours and 61 rows each consisting of the remaining 24 colours. At this actual list profile the prefix-only convex comparison exceeds $.64140$. Its payment is below $.59931$. Deferring four draws lowers the comparison below $.57153$. Direct integer occupancy recursion gives the true weighted expectation below $.36284$. The enlarged zero mark matters in the stochastic comparison because the original mark rises from zero to one on the first positive count.

A separate obstruction covers every positive activity, every admissible mark budget, and both the unmarked and one-marked deletion moments of orders 1 through 78. Keeping the independent-miss comparison and the previous affine growth charge fails even with the exact marginal for every colour. The four deferred draws retain information that these moment prices lose. [All-orders obstruction](Cap79MomentBarrier.md)

## Restoring the root

Use growth $\ell=4.1$ and moment bound $f=.182$ below full degree. Triangle-freeness makes the neighbours independent after conditioning on the colouring outside the closed neighbourhood. The existing deletion bound limits each ordered pair term by $f/\ell^2$ and each ordered triple term by $f/\ell^3$. It uses the list of one marked neighbour in the smaller graph and the partition-function ratio after deleting the two or three distinct neighbours. Consequently the new conditional law closes the inductive moment with
$$
 .0709+.001102\,(78)(77)f/\ell^2+.0000325\,(78)(77)(76)f/\ell^3
 =\frac{7828277759}{43075625000}<.182 .
$$
The growth lower bound $((1+t)41-d-(d/\ell)(g+(t-g)f))e^{-t}$ exceeds $4.100267$ at $d=78$ and $3.966976$ at $d=79$. It decreases with $d$, and full degree requires only positivity. This completes the induction without a graph-order bound. At cap 80 the same calculation would need growth 4.1 at degree 79, where its upper value is below 3.967. At the next lower odd cap, 77, the 40-colour calculation at degree 76 is below $4.013265$ and also falls short of 4.1. [Graph-level induction](lean/continuation/Cap81TripleStar.lean) · [Exact budgets](checks/cap79_suffix.json)

## Verification

The unconditional Lean theorem takes a finite simple graph, triangle-freeness and the degree bound. Its list law covers zero rows and repeated singleton colours. The kernel checks a third rational cover in 73 intervals of nonsingleton counts, with 855 accepted boxes under 24 separate singleton-count theorems. The Reed audit returned `PROUVE-noyau` for the list law, the graph theorem and its application under Lean 4.37.0-rc1 / Mathlib 31ce06e, with only `propext`, `Classical.choice` and `Quot.sound`. [Graph theorem](lean/continuation/Cap79.lean) · [Unconditional list law](lean/continuation/Cap79List.lean) · [Kernel-reduced cover](lean/continuation/Cap79Cover.lean)

Lean MCP accepted the graph application at degree bound 79. Replacing that hypothesis by degree bound 80 produced a degree-hypothesis type mismatch. A second compilation of the list law against the canonical cover produced a byte-identical object. [Application, negative control and axiom audit](checks/cap79_graph_applications.json) · [List rebuild receipt](checks/cap79_list_canonical.json)

All six kernel configurations accepted the exported proof closure for the graph theorem, its unconditional list law and the all-orders independent-miss obstruction. Nanoda checked 23,449 declarations. The replay used the recorded compiled objects of 45 local modules and the pinned Mathlib revision. The receipt identifies their sources, objects, targets and checking binaries. [Six-kernel replay](checks/cap79_graph_kernel.json) · [Target registry](checks/cap79_graph_targets.json)

## Local palettes and edge matchings

The counting proof also gives 41-correspondence-colourability on paper. Give each vertex 41 local labels and each edge a matching of forbidden pairs between its endpoint labels. Complete each matching to a perfect matching. A colouring avoiding the completed matchings satisfies the original constraints. Larger local palettes may first be restricted to any 41 labels.

For each induced subgraph $J$, count its assignments avoiding the inherited matchings. For each root $v$ with degree below 79 in $J$, induct simultaneously on the growth from $J-v$ to $J$ and on the expected mark of its available local labels in a uniform assignment of $J-v$. Condition on the exterior of the closed neighbourhood. Each neighbour chooses independently from a list in its own fibre. Its edge matching with $v$ identifies that fibre bijectively with the root fibre, so its image is a uniform draw from a subset of exactly the original size. Both the growth charge and the four-draw mark estimate above apply on the single root fibre.

Deleting two or three distinct neighbours from $J-v$ multiplies the number of extensions of a fixed remaining assignment by the product of their individual list sizes. The deleted neighbours have no edges between them, so restoring any of the others preserves the marked neighbour's list in its own fibre. The reciprocal sizes cancel this product on positive rows. At a zero row the contribution vanishes. The smaller induced instances give the same growth ratios and the same single retained-mark bound as in the ordinary-colouring induction, since every restored neighbour still lacks $v$. At full degree positive growth suffices. This includes list colouring by using the matching of equal global labels on each edge. The Lean graph endpoint concerns ordinary colouring. [Earlier correspondence-counting argument](DeltaDistribution.md)
