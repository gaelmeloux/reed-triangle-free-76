# Supporting planes for the degree-76 width comparison

Take 76 rows on 40 labels with positive widths $2\le s_i\le40$. Put $x_i=1/s_i$, $y_i=w(s_i)x_i$, $r=\sum x_i$, $r_2=\sum x_i^2$, $c_i=s_i\log(s_i/(s_i-1))$ and $C=\sum c_i$. The 39-trial binomial comparison at parameter $40e^{-C/40}/39$ satisfies
\[
 B_\phi(39,40e^{-C/40}/39)
 \le .07575+.00368919\sum_i y_i+.001237P+.000004T+D/2000
\]
for **every** histogram on the 39 possible widths. This is the zero-singleton numerical input of the cap-77 induction. A single retained draw transfers the scalar result to arbitrary incidence patterns. [Proof at cap 77](Cap77.md) · [One-row comparison](Cap77OneRow.md) · [Independent chord proof](Cap77RetainedChord.md)

## A bound on each rectangle

Start with $19/10\le r\le38$ and $76\le C\le106$. In a rectangle $r\in[l,h]$, $C\in[a,b]$, each row marked at $i$ contributes $y_i(r-x_i)$ to $P$ and $y_i((r-x_i)^2-r_2+x_i^2)$ to $T$. Since $x_i\le1/2$, one has $r_2\le h/2$ and $r-x_i\ge l-x_i\ge0$. Write $\gamma=.00368919$. The first, second and third marked payments together are at least $\sum_i g_{s_i}$ for
\[
 g_s=y_s\{\gamma+.001237(l-x_s)+.000004[(l-x_s)^2-h/2+x_s^2]\}.
\]
This estimate includes the diagonal exclusions in the ordered sums. Dropping them changes the direction needed for a lower payment. [Exact identities and lower bound](lean/continuation/Cap77WidthPlanes.lean)

For $\theta>0$, convexity of the exponential gives
\[
 \frac{D}{2000}\ \ge\ \frac{\theta}{2000}
 \left(1-76\log(61/41)-\log\theta+\sum_i\log(1+2x_i)\right).
\]
The certificate also allows $\theta=0$, giving the lower bound zero. Two further rational numbers $\alpha,\beta$ specify a linear function of $r,C$. For every discrete width check a lower bound $k$ on
\[
 g_s+\frac{\theta}{2000}\log(1+2x_s)-\alpha x_s-\beta c_s .
\]
The minimum of these 39 bounds, multiplied by 76, can be added to $\min(\alpha l,\alpha h)+\min(\beta a,\beta b)$, the constant payment and the constant part of the product tangent. In the auxiliary test with at most 12 width-four rows, the minimum on the 38 other widths applies to all but at most 12 rows. [Rational verifier](checks/Cap77WidthPlanes.py)

The opposite side of each inequality is the decreasing binomial payoff at a rational lower bound on $40e^{-b/40}/39$. The verifier uses the fifth-order Taylor lower bound for $e^{-b/10240}$, raised to the 256th power. Logarithms use a 15-term series in $(z-1)/(z+1)$ with a geometric upper tail, reduced to $1\le z\le2$. Every rounding is directed away from acceptance. The chart starts with the whole rectangle and bisects its longest scaled side. Its terminal records give the depth, the two affine slopes and the tangent point. The verifier reconstructs both children at every split and rejects missing or surplus leaves. The LP used to find slopes plays no part in replay. [Checked analytic inequalities](lean/continuation/Cap77WidthPlanes.lean) · [Tree and slopes](checks/Cap77WidthPlanesData.json.gz)

## Coverage and cross-checks

| Constant, first-mark coefficient | Allowed widths | Trials | Verified leaves |
|---|---|---:|---:|
| $.07575,\ .00368919$ | All widths 2–40 | 39 | 668 |
| $.0745,\ .00412$ | All widths 2–40 | 36 | 282 |
| $.0745,\ .00412$ | At most 12 rows of width four | 40 | 337 |
| $.0758,\ .00412$ | All widths 2–40 | 40 | 1,178 |

The last three rows preserve an alternative payment. Four disjoint rows justify 36 trials. The 1,178-leaf bound says that the ordinary binomial can exceed the payment with constant $.0745$ by at most $.0013$; a separate actual-incidence bound removes at least that much when the individual miss probabilities satisfy the stated near-balance test. The final cap-77 proof uses only the first row. In that row the smallest certified rectangle slack is greater than $1.86\,10^{-8}$. It is a lower bound on slack within this subdivision. [Supporting-plane receipts](checks/Cap77WidthPlanes.json) · [Disjoint-row proof](Cap77RowBalance.md) · [Near-balance test](Cap77AdversaryBalance.md)

Two independently written exact chord checks establish the first row using different subdivisions and a different lower bound for $T$. The uncompressed 40-trial inequality at the same coefficients fails on the all-four histogram. [Integer-root checker](checks/Cap77RetainedChord.json) · [Independent series checker and negative control](checks/Cap77RetainedChordIndependent.json)

To replay all four supporting-plane covers, run `python3 -B checks/Cap77WidthPlanes.py` in the project directory. The named Lean terms prove the ordered identities, the local marked floor, the product tangent, the supporting-plane summation, and the log and exponential enclosures. These six terms passed a fresh 36-module build and six kernel configurations. Nanoda checked 29,213 declarations. The Lean degree-76 chart verifies the first cover on the whole real rectangle and derives the raw mark inequality for all 76-row systems without a singleton. [Named Reed audit](checks/Cap77WidthPlanesReed.json) · [Target registry](checks/Cap77WidthPlanesTargets.json) · [Six-kernel receipt](checks/Cap77WidthPlanesKernel.json) · [Degree-76 chart](Cap77WidthChart.md) · [List theorem](lean/continuation/Cap77ZeroChart.lean#L72)

