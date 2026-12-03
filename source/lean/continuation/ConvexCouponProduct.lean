import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace TriangleFreeTransition.ConvexCoupon
open Finset Real

/-- Scaling the probability of one coupon preserves a quadratic fraction of the
gap between its exponential and Bernoulli avoidance probabilities. -/
theorem expGap {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 ≤ p) :
    t^2 * (exp (-p) - 1 + p) ≤ exp (-t*p) - 1 + t*p := by
  let f (x : ℝ) := exp (-t*x) - 1 + t*x - t^2 * (exp (-x) - 1 + x)
  have hd (x : ℝ) : HasDerivAt f
      ((-t)*exp (-t*x) + t - t^2 * (-exp (-x) + 1)) x := by
    have ht := (((hasDerivAt_id x).const_mul (-t)).exp.sub_const 1).add
      ((hasDerivAt_id x).const_mul t)
    have h := ht.sub (((((hasDerivAt_id x).neg.exp).sub_const 1).add
      (hasDerivAt_id x)).const_mul (t^2))
    convert! h using 1
    simp [id]
    ring
  have mono : Monotone f := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (by
    intro x
    rw [(hd x).deriv]
    have hc := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ 0)
      ht0 (sub_nonneg.mpr ht1) (by ring : t + (1-t) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, mul_neg] at hc
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hc), show exp (-(t*x)) = exp (-t*x) by rw [neg_mul]])
  have h := mono hp
  have hpzero : f 0 = 0 := by simp [f]
  rw [hpzero] at h
  exact sub_nonneg.mp h

private lemma oneBound (x : ℝ) : 1-x ≤ exp (-x) := by linarith [Real.add_one_le_exp (-x)]

/-- The difference bound couples the transform at t and at 1 for the same
finite family. All coupon probabilities are allowed to be zero or one. -/
theorem productGap {ι : Type*} (s : Finset ι) (p : ι → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    (∏ i ∈ s, (1-t*p i)) - t^2 * (∏ i ∈ s, (1-p i)) ≤
       exp (-t * ∑ i ∈ s, p i) - t^2 * exp (-(∑ i ∈ s, p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have z : ∀ i ∈ s, 0 ≤ p i := fun i hi => h0 i (mem_insert_of_mem hi)
    have o : ∀ i ∈ s, p i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have za := h0 a (mem_insert_self ..)
    have oa := h1 a (mem_insert_self ..)
    have comp (x : ℝ) (hx : 0 ≤ x) : t*x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hx]
    let A := ∏ i ∈ s, (1-t*p i)
    let B := ∏ i ∈ s, (1-p i)
    let E := exp (-t * ∑ i ∈ s, p i)
    let F := exp (-(∑ i ∈ s, p i))
    have hBA : B ≤ A := prod_le_prod₀ (fun i hi => sub_nonneg.mpr (o i hi))
      (fun i hi => sub_le_sub_left (comp _ (z i hi)) 1)
    have hB : 0 ≤ B := prod_nonneg (fun i hi => sub_nonneg.mpr (o i hi))
    have hBF : B ≤ F := by
      dsimp [F,B]
      rw [← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod₀ (fun i hi => sub_nonneg.mpr (o i hi)) (fun i _ => oneBound (p i))
    have inner : t^2*(F-B) ≤ E-A := by linarith [ih z o]
    have ea : exp (-(p a)) ≤ exp (-t*p a) := by
      apply exp_le_exp.mpr
      nlinarith [comp _ za]
    have g := expGap ht0 ht1 za
    have small : 0 ≤ exp (-(p a)) - 1 + p a := by linarith [oneBound (p a)]
    have first : exp (-(p a)) * (t^2*(F-B)) ≤ exp (-t*p a) * (E-A) :=
      mul_le_mul ea inner (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hBF)) (exp_pos _).le
    have second : B * (t^2*(exp (-(p a))-1+p a)) ≤ A * (exp (-t*p a)-1+t*p a) :=
      mul_le_mul hBA g (mul_nonneg (sq_nonneg _) small) (le_trans hB hBA)
    simp only [prod_insert ha, sum_insert ha, mul_add, neg_add_rev, Real.exp_add]
    change (1-t*p a)*A - t^2*((1-p a)*B) ≤ exp (-t*p a)*E - t^2*(F*exp (-(p a)))
    linarith

end TriangleFreeTransition.ConvexCoupon
