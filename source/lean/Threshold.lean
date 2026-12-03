import Mathlib

namespace TriangleFreeTransition

/-- Rational upper bound sufficient at the endpoint, obtained by taking eighth powers. -/
theorem expBound : Real.exp (19/8 : ℝ) ≤ 1344/125 := by
  have powEq : (Real.exp (19/8 : ℝ))^8 = (Real.exp 1)^19 := by
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    norm_num
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 19
  have small : (2.7182818286 : ℝ)^19 < (1344/125 : ℝ)^8 := by norm_num
  by_contra! big
  have rev := pow_le_pow_left₀ (show (0:ℝ) ≤ 1344/125 by norm_num) big.le 8
  rw [powEq] at rev
  linarith only [h, small, rev]

/-- Both inequalities used by the induction, with the exact rounding of the palette. -/
theorem thresholdBudget (D : ℕ) (h : 196 ≤ D ∨ 192 ≤ D ∧ D % 2 = 0) :
    Real.exp (19/8 : ℝ) * (33/5) ≤ (1+19/8 : ℝ)*((D/2+2 : ℕ) : ℝ) -
      (D-1 : ℝ)*(1+(19/8)/(33/5)) ∧
    0 < (1+19/8 : ℝ)*((D/2+2 : ℕ) : ℝ) - (D : ℝ)*(1+(19/8)/(33/5)) := by
  have expr := expBound
  by_cases ev : D % 2 = 0
  · have floor : 2*(D/2+2) = D+4 := by omega
    have base : 192 ≤ D := by omega
    have identity : (2:ℝ)*((D/2+2 : ℕ) : ℝ) = (D:ℝ)+4 := by exact_mod_cast floor
    have large : (192:ℝ) ≤ D := by exact_mod_cast base
    constructor <;> linarith only [expr,identity,large]
  · have floor : 2*(D/2+2) = D+3 := by omega
    have base : 197 ≤ D := by omega
    have identity : (2:ℝ)*((D/2+2 : ℕ) : ℝ) = (D:ℝ)+3 := by exact_mod_cast floor
    have large : (197:ℝ) ≤ D := by exact_mod_cast base
    constructor <;> linarith only [expr,identity,large]

end TriangleFreeTransition
