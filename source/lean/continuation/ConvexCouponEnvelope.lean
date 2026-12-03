import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace TriangleFreeTransition.ConvexCoupon
open Real

private lemma peak {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (sum : s+h=1) :
    3125*s^2*h^3 ≤ 108 := by
  have fac : 108*(s+h)^5 - 3125*s^2*h^3 =
      (3*s-2*h)^2 * (12*s^3+76*s^2*h+216*s*h^2+27*h^3) := by ring
  have nn : 0 ≤ (3*s-2*h)^2 * (12*s^3+76*s^2*h+216*s*h^2+27*h^3) := by positivity
  rw [←fac, sum] at nn
  linarith

/-- The positive-list probability mark is bounded by one exponential with a
rational prefactor, uniformly over all nonnegative conditional coupon means. -/
theorem positiveEnvelope (A : ℝ) (hA : 0 ≤ A) :
    (exp (-(13/16)*A) - (13/16)^2 * exp (-A)) / (3/16) ≤
      2.29136 * exp (-(11/16)*A) := by
  let y := exp (-A/16)
  have y0 : 0 ≤ y := (exp_pos _).le
  have y1 : y ≤ 1 := exp_le_one_iff.mpr (by linarith)
  let u : ℝ := (13/16)^2
  have u0 : 0 ≤ u := by norm_num [u]
  have u1 : u ≤ 1 := by norm_num [u]
  have z0 : 0 ≤ u*y^3 := mul_nonneg u0 (pow_nonneg y0 _)
  have z1 : u*y^3 ≤ 1 := (mul_le_mul_of_nonneg_right u1 (pow_nonneg y0 _)).trans (by simpa using pow_le_one₀ y0 y1 (n := 3))
  have bound := peak z0 (sub_nonneg.mpr z1) (show u*y^3+(1-u*y^3)=1 by ring)
  have iden : u^2*(y^2-u*y^5)^3 = (u*y^3)^2*(1-u*y^3)^3 := by ring
  rw [show 3125*(u*y^3)^2*(1-u*y^3)^3 = 3125*(u^2*(y^2-u*y^5)^3) by rw [iden]; ring] at bound
  have v : y^2-u*y^5 ≤ 2.29136*(3/16) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    dsimp [u] at bound ⊢
    linarith only [bound]
  have e13 : y^2 * exp (-(11/16)*A) = exp (-(13/16)*A) := by
    dsimp [y]
    rw [←exp_natCast_mul, ←exp_add]
    congr 1
    ring
  have e16 : y^5 * exp (-(11/16)*A) = exp (-A) := by
    dsimp [y]
    rw [←exp_natCast_mul, ←exp_add]
    congr 1
    ring
  calc
    _ = ((y^2-u*y^5)/(3/16)) * exp (-(11/16)*A) := by rw [←e13,←e16]; dsimp [u]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<3/16)).mpr v) (exp_pos _).le

end TriangleFreeTransition.ConvexCoupon
