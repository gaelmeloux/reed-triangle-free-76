import Mathlib

namespace TriangleFreeTransition

open Finset

private lemma productMixtureExpand {I : Type*} [DecidableEq I]
    (U : Finset I) (u w : I → ℝ) (a b : ℝ) :
    (∏ i ∈ U, (1 + u i * (a + b*w i))) =
      ∑ T ∈ U.powerset, ∑ K ∈ T.powerset,
        a ^ (T.card - K.card) * b ^ K.card *
          ((∏ i ∈ T, u i) * ∏ i ∈ K, w i) := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib]
  have ex := prod_add (fun i => b*w i) (fun _ : I => a) T
  simp only [add_comm a (b * _)] at *
  rw [ex, mul_sum]
  apply sum_congr rfl
  intro K hK
  rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hK)]
  ring

/-- Positive coefficients allow one improved marked marginal to control every
nonconstant mark in a product, even if the marks are dependent. Both sums and
the moment bounds have the same normalization N. -/
theorem markedProductMixture {I F : Type*} [DecidableEq I]
    (U : Finset I) (E : Finset F) (u w : F → I → ℝ)
    {a b r f N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (moment : ∀ T ⊆ U, ∀ K ⊆ T,
      (∑ e ∈ E, (∏ i ∈ T, u e i) * ∏ i ∈ K, w e i)
        ≤ N * (r^T.card) * ((1-f)*((0:ℝ)^K.card)+f)) :
    (∑ e ∈ E, ∏ i ∈ U, (1 + u e i * (a + b*w e i))) ≤
      N*((1-f)*(1+r*a)^U.card + f*(1+r*(a+b))^U.card) := by
  classical
  simp_rw [productMixtureExpand]
  rw [sum_comm]
  calc
    _ ≤ ∑ T ∈ U.powerset, ∑ K ∈ T.powerset, a^(T.card-K.card)*b^K.card*
        (N*r^T.card*((1-f)*((0:ℝ)^K.card)+f)) := by
      apply sum_le_sum
      intro T hT
      rw [sum_comm]
      apply sum_le_sum
      intro K hK
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment T (mem_powerset.mp hT) K
        (mem_powerset.mp hK)) (by positivity)
    _ = N*(1-f)*(∏ _i ∈ U, (1+r*(a+b*0))) +
        N*f*(∏ _i ∈ U, (1+r*(a+b*1))) := by
      rw [productMixtureExpand, productMixtureExpand, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro K hK
      simp only [prod_const, one_pow]
      ring
    _ = _ := by simp only [mul_zero, add_zero, mul_one, prod_const]; ring

end TriangleFreeTransition
