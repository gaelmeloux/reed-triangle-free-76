import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

namespace TriangleFreeTransition.Cap77NarrowBinary

open Finset

/-- Two product witnesses give a lower bound for their mixed first moment.
The geometric input `g` is per colour. -/
theorem mixedMass {C : Type*} (S : Finset C) (hne : S.Nonempty) (p e : C → ℝ)
    (g r : ℝ) (hp : ∀ c ∈ S, 0 ≤ p c) (he : ∀ c ∈ S, 0 ≤ e c)
    (hg : 0 ≤ g) (hr : 0 ≤ r)
    (gp : g^S.card ≤ ∏ c ∈ S, p c) (er : r^S.card ≤ ∏ c ∈ S, e c) :
    (S.card : ℝ)*g*r ≤ ∑ c ∈ S, p c*e c := by
  have hn := card_pos.mpr hne
  have hnc : (0 : ℝ) < S.card := by exact_mod_cast hn
  have prod : (g*r)^S.card ≤ ∏ c ∈ S, p c*e c := by
    rw [mul_pow,prod_mul_distrib]
    exact mul_le_mul gp er (pow_nonneg hr _) (prod_nonneg hp)
  have am := Real.geom_mean_le_arith_mean S (fun _ => (1:ℝ)) (fun c => p c*e c)
    (fun _ _ => zero_le_one) (by simpa using hnc) (fun c hc => mul_nonneg (hp _ hc) (he _ hc))
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at am
  have root := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hg hr) _) prod (inv_nonneg.mpr hnc.le)
  rw [Real.pow_rpow_inv_natCast (mul_nonneg hg hr) hn.ne'] at root
  have result := (le_div_iff₀ hnc).mp (root.trans am)
  linarith only [result]

/-- A signed multiple of an interval estimate is bounded by an endpoint. -/
theorem endpoint (x l u q : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    x*q ≤ max (l*q) (u*q) := by
  rcases le_total 0 q with h | h
  · exact (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hl h).trans (le_max_left _ _)

/-- A finite rational certificate for a marked estimate with a mean cutoff,
two-sided group masses, and an original geometric-product lower bound. -/
theorem dualPrice {C : Type*} (S : Finset C) (hne : S.Nonempty)
    (p e B l u : C → ℝ) (g r a lam : ℝ)
    (hp : ∀ c ∈ S, 0 ≤ p c) (he : ∀ c ∈ S, 0 ≤ e c)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (gp : g^S.card ≤ ∏ c ∈ S, p c) (er : r^S.card ≤ ∏ c ∈ S, e c)
    (limits : ∀ c ∈ S, l c ≤ p c ∧ p c ≤ u c) (cut : ∑ c ∈ S, p c ≤ a) :
    ∑ c ∈ S, p c*B c ≤ lam*a +
      ∑ c ∈ S, max (l c*(B c-lam+e c)) (u c*(B c-lam+e c)) -
      (S.card : ℝ)*g*r := by
  have each (c) (hc : c ∈ S) :
      p c*B c ≤ lam*p c + max (l c*(B c-lam+e c)) (u c*(B c-lam+e c)) - p c*e c := by
    have H := endpoint (p c) (l c) (u c) (B c-lam+e c) (limits c hc).1 (limits c hc).2
    linarith only [H]
  have H := sum_le_sum each
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at H
  linarith only [H,mul_le_mul_of_nonneg_left cut hlam,mixedMass S hne p e g r hp he hg hr gp er]

/-- With projected rows {c,forced} and {j,k}, erasing c leaves two binary
incidences on the tracked labels j,k. Charging only one overstates their product. -/
theorem forcedPeerControl : ((1/2 : ℚ)^2) < (1/2)^1 := by norm_num

end TriangleFreeTransition.Cap77NarrowBinary
