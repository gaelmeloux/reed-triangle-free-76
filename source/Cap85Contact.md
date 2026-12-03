# Extending a four-colour assignment at 153 attachment edges

Let $C$ be a finite triangle-free graph of maximum degree at most 85. Prescribe at most four distinct colours to exterior contacts from a palette of 44. Suppose each interior vertex adjacent to a contact has degree at most 84 inside $C$. Write $W_i$ for the interior vertices touching a contact prescribed colour $i$, and put $m=\sum_i|W_i|$. **If $m\le153$, some 44-colouring of $C$ respects the entire assignment.** In particular, at most 153 attachment edges suffice. The assumptions hold for a component of $G-N[v]$ in a triangle-free graph $G$ of maximum degree 85, irrespective of the colours on the rest of that graph.

The number 153 is a sufficient threshold. The [counting theorem](UpperCount.md) supplies more information than the existence of a 44-colouring. For an interior boundary vertex $x$ and a uniform colouring of $C-x$, let $s$ be the number of available colours at $x$. Write $\mathbb E_0$ for expectation in this deleted graph. The growth and mark invariants give
$$
 L_x=\mathbb E_0 s=Z(C)/Z(C-x)\ge\ell=4.624,
 \qquad \mathbb E_0 w(s)\le f=.16852 .
$$
In the uniform colouring of $C$, the list-size law at $x$ gives each old state weight $s/L_x$. In particular the probability that $x$ is frozen is at most $f/\ell$, since $w(1)=1$ and every value of $w$ is nonnegative.

## One prescribed fibre

Suppose no colouring of $C$ avoids a specified colour on $W$. By global permutation, every colouring uses every colour on $W$. Moreover each colour $c$ must occur on a **frozen** vertex of $W$ in every colouring. Otherwise change every $c$-vertex of $W$ to any available alternative. Their original colour class is independent, so these changes are simultaneously proper. Thus $44\le |W|f/\ell$ after averaging. A single rejected fibre needs at least **1,208** interior neighbours. This conclusion allows edges inside $W$.

## Two or three prescribed fibres

Label the prescribed colours $1,\ldots,r$. Randomly relabel a uniform colouring of $C$, and partition the other $44-r$ colours into $r$ disjoint pools of the most equal possible sizes, one per label. Randomize which labels have the larger pool. At every vertex coloured $i$ in $W_i$, seek an available alternative in pool $i$. If every such vertex has an alternative, make all those changes. Two changed vertices of the same old colour are nonadjacent. Changed vertices of different old colours take colours from disjoint pools. A replacement avoids the old colours of all neighbours, and lies outside every prescribed label.

For one prescribed incidence $(i,x)$ with original list size $s\ge1$, the probability that the randomly relabelled colour of $x$ is $i$ and the available alternatives miss its pool equals $\rho_r(s)/44$, where
$$
 \rho_r(s)=\mathbb E_b\frac{\binom{43-b}{s-1}}{\binom{43}{s-1}}.
$$
Here $b$ is the size of the pool assigned to $i$. After fixing the image of the old colour, its $s-1$ alternatives are a uniform subset of the other 43 colours. Averaging over full colourings therefore gives a per-incidence failure probability $\mathbb E_0[s\rho_r(s)]/(44L_x)$. The term at $s=0$ is zero. At $s=44$ the pool is nonempty and the term is again zero.

| Labels $r$ | Pool sizes | $A_r=\max_{1\le s<44}s\rho_r(s)/(44-s)$ | Maximizing $s$ | Minimum incidences in a rejection |
|---:|---|---:|---:|---:|
| 2 | 21, 21 | $22/903$ | 2 | 213 |
| 3 | 13, 14, 14 | $29/861$ | 3 | 154 |

The pointwise inequalities imply $\mathbb E_0[s\rho_r(s)]\le A_r(44-L_x)$. The expected number of failed incidences is at most
$$
                 m\,A_r\frac{44-\ell}{44\ell}.
$$
A rejected prescription has at least one failure for every choice of colouring and pools. This proves the last column.

To conclude for all assignments of at most four colours, choose an inclusion-minimal rejected subfamily. One, two and three fibres require at least 1,208, 213 and 154 incidences respectively. Four minimal fibres require $4(45-4)=164$ by the [minimal-fibre bound](Cap85Fibres.md). Each of these counts is also a lower bound on the total number of attachment edges.

## Prescribing colours on vertices of the original graph

Every independent set of **at most 14 vertices** can be made monochromatic in any finite triangle-free graph of maximum degree at most 85. Delete the set, then forbid its common prescribed colour on its neighbourhood. The distinct interior neighbours number at most $14\cdot85=1190<1208$, and each has lost an edge. Restoring the independent set in the omitted colour gives the required colouring.

**Any five specified vertices can receive five distinct prescribed colours**, including vertices adjacent to one another. Fix $T$ with $|T|\le5$ and look at the available lists $L_x$ in a uniform colouring of the entire graph. Counting each colouring after deleting $x$ gives $\mathbb E(1/|L_x|)\le Z(G-x)/Z(G)<1/4.4941$, by the full-degree growth estimate. Therefore some starting colouring has $\sum_{x\in T}1/|L_x|<5/4$. If the lists on $T$ lacked distinct representatives, Hall would supply $2\le j\le5$ of them with union of size at most $j-1$. Their reciprocals alone would sum to at least $j/(j-1)\ge5/4$. Choosing distinct representatives gives a simultaneous proper recolouring on $T$, and a permutation gives the prescribed names.

**Every proper precolouring of up to three vertices extends.** For three distinct prescribed colours, use the full-degree growth estimate $Z(G)/Z(G-u)>4.4941$ at every vertex. In the uniform colouring, two specified distinct vertices $u,v$ have equal colours with probability at most $Z(G-u)/Z(G)$ because a colouring away from $u$ determines at most one extension giving $u$ the colour of $v$. The union of the three pair events has probability below $3/4.4941<1$. Relabel a colouring that gives the three vertices different colours. The same argument works for two different labels. [Lean deletion injection and rainbow triple](lean/continuation/Cap85ContactPrecolour.lean)

If exactly two of the three vertices $u,v,w$ have the same prescribed colour, call them $u,v$. They are nonadjacent. Delete them and forbid the common colour on $N(u)\cup N(v)\cup\{w\}$. The surviving neighbours have degree at most 84 and expected total frozen count at most $170f/\ell$. The extra vertex $w$ contributes at most one, even if it has full degree. The total is below 44, so some colour can be omitted from the entire set by the one-fibre argument. That colour and the colour of $w$ are different. Relabel them to the two targets and restore $u,v$. An all-equal proper precolouring is covered by the independent-set result.

## Controls and verification

Disjointness of the pools is necessary for the simultaneous move. On a single edge whose ends are coloured differently, either end may have the same third colour as its available replacement. Assigning that shade to both ends fails. At four labels, the balanced-pool calculation alone gives only 117 incidences. The bound of 164 uses minimality. Sharpness of the 153-edge extension threshold remains open.

Lean proves the simultaneous move for arbitrary graphs, the frozen-colour implication, the two finite binomial inequalities, the passage from a pointwise estimate to a deletion-average bound, and the three integer roundings. It also proves the equal-pair deletion injection, the three-vertex rainbow consequence of growth, the reciprocal-list Hall bound and the simultaneous recolouring on five marked vertices. All twelve targets passed the Reed axiom audit and fresh-source replay in six kernel configurations. The probability calculation under random relabelling and its application to the existing graph-count invariants are proved above. Independently enumerating all palette permutations and pool sizes on three-vertex paths verified 396 per-vertex probabilities and 17,440 simultaneous repairs, including tests involving 22 unextendible assignments. [Lean source](lean/continuation/Cap85Contact.lean) · [Independent kernel replay](checks/Cap85Contact_kernel.json) · [Direct controls](checks/Cap85Contact.py) · [Exact results](checks/Cap85Contact.json)
