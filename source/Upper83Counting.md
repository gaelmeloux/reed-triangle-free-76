# Forty-three colours at cap 83

Every finite simple triangle-free graph of maximum degree at most 83 has a proper 43-colouring. At maximum degree at most 80, 42 colours suffice. The induction counts all proper colourings of induced subgraphs, so the order is unrestricted. Together with the established caps this gives Reed’s ordinary-colouring bound at every actual maximum degree at least 82 and at degree 80. The 39 odd caps from five through 81 remain open in this project. [Unconditional graph theorem, Cap83.cap83](lean/continuation/Cap83DualApplication.lean#L40) · [Six-kernel graph replay](checks/cap83_dual_kernel.json) · [Cap-80 graph theorem](lean/continuation/Upper83Even.lean#L181) · [Earlier cap-85 proof](UpperCount.md)

## An ordered pair of neighbours

Fix the positive-size weight $w$ from the cap-85 proof. In order of positive list sizes one through seven its values are $1,.133884,.059219,.031221,.016503,.007420,.002358$. It is zero elsewhere. For independent neighbour lists of positive sizes $s_i$ put
$$
R=\sum_i 1/s_i,\qquad U=\sum_i w(s_i)/s_i,\qquad
P=\sum_{i\ne j}\frac{w(s_i)}{s_i s_j}.
$$
The sum runs over ordered pairs. For the number $X$ of colours missed by independent uniform draws, let $A=\mathbb E X$. The new conditional inequality at 43 colours and $d\le82$ draws is
$$
\mathbb E w(X)\le .056+P/500.
$$
An empty list gives zero on both sides of the corresponding inequality for unnormalized counts. The empty neighbourhood is also covered. [List theorem](lean/continuation/Upper83Lists.lean)

Suppose the graph induction has growth bound $\ell=4.4$ and marked moment bound $f=.181$ below full degree. On deleting the root, fix two different neighbours $i,j$. They are nonadjacent by triangle-freeness. Removing both cancels $1/(s_i s_j)$ from the count, retains the single weight $w(s_i)$ and costs at most $\ell^{-2}$ in the ratio of partition functions. The induction at $i$ bounds the remaining normalized expectation by $f$. Neighbours with empty lists make zero contribution before cancellation. Summing over the ordered pairs bounds the new moment by
$$
.056+\frac{82\cdot81}{500}\frac{.181}{4.4^2}
=\frac{872141}{4840000}<.181 .
$$
Each marked term uses two actual, distinct vertices, so this deduction requires no independence of the two list sizes under the exterior law. [Graph induction](lean/continuation/Cap83DualStar.lean)

## Proof of the conditional inequality

The existing zero-padded binomial comparison bounds $\mathbb E w(X)$ by $2.3252\exp(-.70592 A)$. The mark is also bounded by one. For $g=.551314$, two growth tangents give
$$
(1+t)43-d-gR-(t-g)U\le E_t A,qquad
(t,E_t)=(2.20405,9.06165),(3,20.086).
$$
These follow from the existing list charge $h_t(s)\le g+(t-g)w(s)$ and $\exp(t)\le E_t$. The second tangent gives the stronger estimate on some profiles with many singletons. [Coupon envelope](lean/continuation/UpperEnvelope.lean) · [Tangent and list checks](lean/continuation/Upper83Lists.lean)

The inequalities $0\le U\le R\le82$ and $P\ge0$ are immediate. Removing the diagonal from $RU$ costs at most $U$, since $1/s_i\le1$. Checking each of the 43 positive sizes and summing gives
$$
d\le43R-42U,\qquad R\le16.1+7U,\qquad R\le13.4+11.1U .
$$
Over this entire real domain the two tangent inequalities imply
$$
\min(1,2.3252\exp(-.70592 A))\le .056+P/500.
$$

For a box $u_l\le U\le u_h$, $r_l\le R\le r_h$, use $d\le\min(82,43r_h-42u_l)$ and $P\ge\max(0,r_l-1)u_l$. The tangents at these bounds give a lower bound $a$ for $A$, also truncated below at zero. A leaf is certified when a linear constraint rules it out, the payment already reaches one, or the payment multiplied by a lower bound on $\exp(.70592 a)$ reaches $2.3252$. Recursive bisection covers the initial square $[0,82]^2$, including all box boundaries. Lean uses the sixteenth power of the cubic exponential Taylor polynomial at one sixteenth of the argument. Its rational certificate reduces in the kernel. The independent Python replay uses a direct Taylor polynomial through degree 32, a different splitting rule and 403 leaves. [Real-domain Lean certificate](lean/continuation/Upper83Scalar.lean) · [Independent rational replay](checks/upper83_count.py) · [Exact output](checks/upper83_count.json)

For the unchanged growth inequality, substituting $\ell=4.4$ and $f=.181$ gives $G(43,82)>4.4059008$ and $G(43,83)>4.2742153$. Only positivity is needed at full degree. This closes the simultaneous induction on graph order. Testing the same chart for 43 colours at cap 84 requires $G(43,83)\ge4.4$, which fails. At 42 colours and cap 81 the required $G(42,80)\ge4.4$ also fails, with $G(42,80)<4.31569$. Taking just the $2.20405$ tangent on twenty singleton lists and 62 full lists bounds the mark by more than $.9948$ against a pair payment of $.8737$. Taking just the $3$ tangent on 82 lists of size five gives more than $.1383$ against $.0648$. Each calculation tests the scalar deduction for a single tangent. [Exact growth and one-tangent controls](checks/upper83_count.json) · [Obstruction for the earlier exponential product at its recorded moment time and rate](Cap83Dual.md)

## Forty-two colours at cap 80

For 42 colours and $d\le79$, take $b=.059$, $c=.002083$ in $\mathbb Ew(X)\le b+cP$. Lean derives this estimate from the cap-83 scalar certificate. Set $d'=d+3$, $R'=R+.07$, $U'=U$, $A'=A+.048$ and $P'=P+.07U$. The per-list inequalities at 42 give $d\le42R-41U$ and the two upper bounds on $R$ with constant terms $16.1d/82$ and $13.4d/82$. Together with the two 42-colour tangents, they give all hypotheses of the existing 43-colour real-domain bound at the primed values. Returning to $A$ costs a factor of at most $\exp(.70592\cdot.048)<1.035$. Since $P\ge(R-1)U\ge (U-1)U$, the inequality $U\le4+P/12$ absorbs the extra $.07U$ into the stated coefficients.

The direct rational check uses 260 boxes and the 42-colour tangents on the original domain. The sub-full growth exceeds $4.44737$, full growth exceeds $4.31568$ and the marked moment is at most $1732727863/9680000000<.181$. The graph theorem uses the same pair-deletion induction. [Cap-80 scalar, list and graph theorems](lean/continuation/Upper83Even.lean) · [Independent rational bounds at 80](checks/upper83_count.json) · [Direct applications and Reed audit](checks/upper83_even_applications.json) · [Cap-80 clean-source kernel replay](checks/upper83_even_kernel.json)
