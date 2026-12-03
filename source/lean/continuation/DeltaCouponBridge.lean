import PositiveCoupon
import ConvexCouponEnvelope
import ConvexCouponProduct
import DeltaDistributionBudget

namespace TriangleFreeTransition.DeltaCount
open Finset

variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

theorem convexMissProduct (U : Finset I) (L : I → Finset C) :
    ((∏ c : C, (1-(13/16:ℝ) * ∏ i ∈ U, avoidCoupon (L i) c)) -
        (13/16:ℝ)^2 * ∏ c : C, (1 - ∏ i ∈ U, avoidCoupon (L i) c)) / (3/16:ℝ) ≤
      prefactor * Real.exp (-(11/16:ℝ) * ∑ c : C, ∏ i ∈ U, avoidCoupon (L i) c) := by
  let p (c : C) := ∏ i ∈ U, avoidCoupon (L i) c
  have each (i : I) (c : C) : 0 ≤ avoidCoupon (L i) c ∧ avoidCoupon (L i) c ≤ 1 := by
    unfold avoidCoupon
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)⟩
  have p0 (c : C) : 0 ≤ p c := prod_nonneg (fun i _ => (each i c).1)
  have p1 (c : C) : p c ≤ 1 := by
    simpa only [p,prod_const_one] using
      prod_le_prod₀ (s := U) (fun i _ => (each i c).1) (fun i _ => (each i c).2)
  have bound := ConvexCoupon.productGap univ p (by norm_num : (0:ℝ) ≤ 13/16)
    (by norm_num : (13/16:ℝ) ≤ 1) (fun c _ => p0 c) (fun c _ => p1 c)
  apply (div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 3/16)).trans
  have e := ConvexCoupon.positiveEnvelope (∑ c : C, p c) (sum_nonneg (fun c _ => p0 c))
  simpa only [p,show prefactor = (2.29136:ℝ) by norm_num [prefactor]] using e

/-- Conditional missing-colour estimate, with zero contribution from an empty list. -/
theorem couponWithMean (U : Finset I) (L : I → Finset C) :
    (∑ g ∈ starChoices U L, if missCount g = 0 then 0 else (3/16:ℝ)^(missCount g-1)) ≤
      (∏ i ∈ U, ((L i).card:ℝ)) * (prefactor *
        Real.exp (-(11/16:ℝ)*(∑ c : C, ∏ i ∈ U, avoidCoupon (L i) c))) := by
  apply (PositiveCoupon.starPositiveMark U L (3/16) (by norm_num) (by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => Nat.cast_nonneg _))
  simpa only [PositiveCoupon.productDiff, show (1-(3/16):ℝ) = 13/16 by norm_num]
    using convexMissProduct U L

end TriangleFreeTransition.DeltaCount
