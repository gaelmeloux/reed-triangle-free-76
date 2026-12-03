import Mathlib

namespace TriangleFreeTransition.Cap79Probability

def denom : ℕ := 65536

def lowerPoly (x : ℚ) : ℚ :=
  max 0 (1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120)

def numerator (loss : ℚ) (n : ℕ) : ℕ :=
  min denom ⌊(denom:ℚ) * lowerPoly (loss/(16*n))^16⌋₊

def prob (loss : ℚ) (n : ℕ) : ℚ := (numerator loss n : ℚ)/denom

/-- The integrating factor leaves only the negative last Taylor term in the derivative. -/
theorem polynomialLower (x : ℝ) (hx : 0 ≤ x) :
    1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 ≤ Real.exp (-x) := by
  let H := fun y : ℝ => Real.exp y * (1-y+y^2/2-y^3/6+y^4/24-y^5/120)
  have derivH (y : ℝ) : deriv H y = -(Real.exp y * y^5 / 120) := by
    have h₁ := (hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)
    have h₂ := h₁.add ((hasDerivAt_pow 2 y).div_const 2)
    have h₃ := h₂.sub ((hasDerivAt_pow 3 y).div_const 6)
    have h₄ := h₃.add ((hasDerivAt_pow 4 y).div_const 24)
    have h₅ := h₄.sub ((hasDerivAt_pow 5 y).div_const 120)
    calc
      _ = _ := ((Real.hasDerivAt_exp y).mul h₅).deriv
      _ = _ := by norm_num; ring
  have mono : AntitoneOn H (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · dsimp [H]; fun_prop
    · dsimp [H]; fun_prop
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [derivH]
      exact neg_nonpos.mpr (by positivity)
  have h := mono (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx
  simp [H] at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  simpa [mul_comm] using h

/-- Dyadic lower mass used in the cap-79 binomial polynomial. -/
theorem prob_spec (loss : ℚ) (n : ℕ) (hl : 0 ≤ loss) (hn : 1 ≤ n) :
    0 ≤ prob loss n ∧ prob loss n ≤ 1 ∧
      (prob loss n : ℝ) ≤ Real.exp (-(loss:ℝ)/n) := by
  let x : ℚ := loss/(16*n)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have denomPos : (0:ℚ) < denom := by norm_num [denom]
  have lo : 0 ≤ lowerPoly x := le_max_left _ _
  have poly : (lowerPoly x : ℝ) ≤ Real.exp (-(x:ℝ)) := by
    have p := polynomialLower (x : ℝ) (by exact_mod_cast hx)
    unfold lowerPoly
    push_cast
    exact max_le (Real.exp_pos _).le p
  have bound : (numerator loss n : ℚ) ≤ (denom:ℚ)*lowerPoly x^16 := by
    apply le_trans (Nat.cast_le.mpr (min_le_right ..))
    apply Nat.floor_le
    positivity
  have quot : prob loss n ≤ lowerPoly x^16 :=
    (div_le_iff₀ denomPos).mpr (by linarith only [bound,mul_comm (denom:ℚ) (lowerPoly x^16)])
  refine ⟨div_nonneg (Nat.cast_nonneg _) denomPos.le, ?_, ?_⟩
  · exact (div_le_one denomPos).mpr (Nat.cast_le.mpr (min_le_left ..))
  · have p16 := pow_le_pow_left₀ (show 0 ≤ (lowerPoly x : ℝ) by exact_mod_cast lo) poly 16
    have lift : (prob loss n:ℝ) ≤ (lowerPoly x:ℝ)^16 := by exact_mod_cast quot
    apply lift.trans
    rw [← Real.exp_natCast_mul] at p16
    convert p16 using 2
    dsimp [x]
    push_cast
    ring

end TriangleFreeTransition.Cap79Probability
