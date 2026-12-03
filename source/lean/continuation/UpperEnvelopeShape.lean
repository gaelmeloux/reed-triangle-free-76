import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace TriangleFreeTransition.UpperEnvelope
open Polynomial

/-- The factor left after removing the common power `(1-p)^37` from the
binomial expectation. The coefficients are entered as integers over a common
denominator to simplify the derivative certificate. -/
noncomputable def headPoly : Polynomial ℝ :=
  C (1/1000000 : ℝ) * (C 1866116 + C 30937188 * X - C 98157300 * X^2 +
    C 745711056 * X^3 + C 1552952927 * X^4 + C 9267591651 * X^5 +
    C 26493380093 * X^6 + C 52365617613 * X^7)

noncomputable def objective (p : ℝ) : ℝ :=
  Real.exp (31.06048*p) * (1-p)^37 * headPoly.eval p

/-- Positive scaling of the polynomial factor in the derivative after removing
the exponential and the common power of `1-p`. -/
private def slope (x : ℝ) : ℝ :=
  15510433356 - 366379916848*x + 1605883676067*x^2 + 2026816923571*x^3 +
    6047037685436*x^4 + 7298291414084*x^5 - 185636533844553*x^6 -
    1172252389786555*x^7 - 1270704076997058*x^8

private theorem objectiveDeriv (x : ℝ) : HasDerivAt objective
    (Real.exp (31.06048*x) * (1-x)^36 * (slope x / 781250000)) x := by
  have e := ((hasDerivAt_id x).const_mul (31.06048 : ℝ)).exp
  have p := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 37
  convert! (e.mul p).mul (headPoly.hasDerivAt x) using 1
  · norm_num [headPoly, slope, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    ring

private theorem between {a x b : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ u : ℝ, 0 ≤ u ∧ x = (a+b*u)/(1+u) := by
  let u := (x-a)/(b-x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  refine ⟨u, hu, (eq_div_iff (by linarith : 1+u ≠ 0)).mpr ?_⟩
  dsimp [u]
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

/- On each gap make the substitution x=(a+b*u)/(1+u). All nine coefficients
of the transformed slope polynomial have the displayed strict sign. -/
set_option maxHeartbeats 2000000 in
private theorem gapOne {x : ℝ} (ha : 0 ≤ x) (hb : x < 0.0587888) : 0 < slope x := by
  obtain ⟨u, hu, rfl⟩ := between ha hb
  unfold slope
  have hd : 0 < 1+u := by linarith
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
private theorem gapTwo {x : ℝ} (ha : 0.0587889 ≤ x) (hb : x < 0.1319889) : slope x < 0 := by
  obtain ⟨u, hu, rfl⟩ := between ha hb
  unfold slope
  have hd : 0 < 1+u := by linarith
  field_simp
  ring_nf
  linarith only [show 0 ≤ u by positivity, pow_nonneg hu 2, pow_nonneg hu 3,
    pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8]

set_option maxHeartbeats 2000000 in
private theorem gapThree {x : ℝ} (ha : 0.131989 ≤ x) (hb : x < 0.2121234) : 0 < slope x := by
  obtain ⟨u, hu, rfl⟩ := between ha hb
  unfold slope
  have hd : 0 < 1+u := by linarith
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
private theorem gapFour {x : ℝ} (ha : 0.2121235 ≤ x) (hb : x < 1) : slope x < 0 := by
  obtain ⟨u, hu, rfl⟩ := between ha hb
  unfold slope
  have hd : 0 < 1+u := by linarith
  field_simp
  ring_nf
  linarith only [show 0 ≤ u by positivity, pow_nonneg hu 2, pow_nonneg hu 3,
    pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8]

/-- The full compact interval reduces to three rational boxes of width 10⁻⁷. -/
theorem ofPeakBounds
    (one : ∀ p ∈ Set.Icc (0.0587888 : ℝ) 0.0587889, objective p ≤ 2.3252)
    (two : ∀ p ∈ Set.Icc (0.1319889 : ℝ) 0.131989, objective p ≤ 2.3252)
    (three : ∀ p ∈ Set.Icc (0.2121234 : ℝ) 0.2121235, objective p ≤ 2.3252)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : objective p ≤ 2.3252 := by
  have cont : Continuous objective := by
    unfold objective
    fun_prop
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) cont.continuousOn
  apply (hmax hp).trans
  rcases hx.1.eq_or_lt with he|hx0
  · subst x
    norm_num [objective, headPoly]
  rcases hx.2.eq_or_lt with he|hx1
  · subst x
    norm_num [objective]
  have hs := (hmax.isLocalMax (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero (objectiveDeriv x)
  have hn : slope x = 0 := by
    have he := (Real.exp_pos (31.06048*x)).ne'
    have hpow := (pow_pos (sub_pos.mpr hx1) 36).ne'
    simpa [he, hpow, mul_eq_zero] using hs
  by_cases h1 : x < 0.0587888
  · exact False.elim ((gapOne hx0.le h1).ne' hn)
  by_cases h2 : x ≤ 0.0587889
  · exact one x ⟨le_of_not_gt h1, h2⟩
  by_cases h3 : x < 0.1319889
  · exact False.elim ((gapTwo (le_of_not_ge h2) h3).ne hn)
  by_cases h4 : x ≤ 0.131989
  · exact two x ⟨le_of_not_gt h3, h4⟩
  by_cases h5 : x < 0.2121234
  · exact False.elim ((gapThree (le_of_not_ge h4) h5).ne' hn)
  by_cases h6 : x ≤ 0.2121235
  · exact three x ⟨le_of_not_gt h5, h6⟩
  exact False.elim ((gapFour (le_of_not_ge h6) hx1).ne hn)

end TriangleFreeTransition.UpperEnvelope
