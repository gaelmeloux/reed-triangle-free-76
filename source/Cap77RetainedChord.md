# One retained row pays for all positive widths above one at degree 76

Fix exactly 76 positive lists on 40 labels, each of width $s_i\ge2$. With the marks of the [degree-76 comparison](Cap77NarrowTilt.md), set $x_i=1/s_i$, $y_i=w(s_i)/s_i$, $U=\sum_i y_i$, $P=\sum_{i\ne j} y_i x_j$, $T=\sum_{i,j,k\text{ distinct}}y_i x_j x_k$, and $D=\prod_i(1+2/s_i)/(61/41)^{76}$. Put
$$
 p=\biggl(\prod_i (1-1/s_i)^{s_i}\biggr)^{1/40},\qquad
 Z\sim\mathrm{Bin}(39,40p/39).
$$
For $\phi(0)=1.866116$ and $\phi(j)=w(j)$ at $j\ge1$, the following comparison holds for **every** width histogram:
$$
  \mathbb E\phi(Z)\le .07575+.00368919U+.001237P+.000004T+D/2000 .
$$

To apply this to arbitrary row overlaps, take a single one of the 76 rows in the disjoint-row theorem. If $A$ is the true mean number of misses, that theorem bounds the actual mark by the binomial payoff with 39 trials and parameter $A/39$. At least one draw always occurs, so $A\le39$. The miss-probability product and arithmetic–geometric mean give $A\ge40p$ for every overlap. Monotonicity of the decreasing payoff now gives the displayed comparison. This application uses the graph-independent row-compression argument and its Lean-checked characteristic-polynomial identity. [One-row comparison](Cap77RowBalance.md) · [Row charge derivation](Cap77Product.md)

Fix the numbers of rows of widths two, three and four. For each of the remaining $n$ rows the reciprocal belongs to $[1/40,1/5]$. Use the endpoint chords from the [ordinary-binomial verification](Cap77NoFourChord.md) for the negative log miss product, the positive log payment product, and lower affine supports for $w(s)/s$. A single real parameter $K\in[0,n]$ describes both chords, and the wide-row reciprocal sum is $r'=n/40+7K/40$.

Write $r=\sum_i x_i$, $J=\sum_i x_i^2$, and $H$ for the set of rows with widths at most four. The exact ordered factors for marked row $i$ in $P,T$ are $r-x_i$ and $r^2-2rx_i+2x_i^2-J$, respectively. For the primary verifier use
$$
 J\le \sum_{i\in H}x_i^2 + (9/40)r'-n/200 ,
$$
the endpoint chord for $x^2$. Use each actual $x_i$ for $i\in H$ and the worst wide-row value $x_i=1/5$ in both factors. The triple factor decreases with $x_i$ since $r\ge76/40$. With $J$ replaced by its upper bound, each factor increases with $K$ since $2r-2x_i-9/40>0$. The wide-row factor is nonnegative throughout each certified interval. Thus the lower end of an interval in $K$ bounds all the payments from below, and the upper end bounds the decreasing binomial payoff from above.

The primary verifier checks the two log-chord directions by rational powers for every width 5–40. Directed integer root extraction and downward multiplication enclose the binomial parameter and product payment. Integer Bernstein evaluation and subdivision certify 180,719 intervals covering **79,079** choices of the three narrow counts. The proof uses no assumption on list overlap. [Integer verifier](checks/Cap77RetainedChord.py) · [Primary receipt](checks/Cap77RetainedChord.json)

The separate arithmetic replay uses rational logarithm series and exponential lower bounds. It bounds the wide sum of squares by $r'/5$ and drops one positive $x_i^2$ per marked row in the triple factor. It closes 224,761 ternary intervals and uses only the zero line and width-5-to-6 support for the wide marks. Its negative control keeps the same lower mean and price but switches the comparison to 40 trials. The all-width-four histogram then exceeds the payment by at least $.000290277$. This tests the comparison itself and makes no lower claim for an actual list expectation. [Separate checker](checks/Cap77RetainedChordIndependent.py) · [Separate receipt](checks/Cap77RetainedChordIndependent.json)

The scalar cover is an exact finite computation with a paper reduction. It has no new Lean declaration. It covers the zero-singleton sector of the local degree-76 graph inequality. The computations in this note do not cover positive singleton counts.
