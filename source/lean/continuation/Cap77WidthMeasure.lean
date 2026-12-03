import Cap77WidthChartDefs
import Cap79Prefix
import UpperCount

namespace TriangleFreeTransition.Cap77WidthMeasure

open Finset Cap77WidthChart

/-- The chart's integer payoff includes the convex value at zero. -/
theorem markCoefficient (j : ℕ) : (markNat j:ℝ) = 1000000*UpperCount.phi j := by
  by_cases small : j < 8
  · interval_cases j <;> norm_num [markNat,UpperCount.phi,UpperCount.w]
  · have far : 8 ≤ j := by omega
    rw [UpperCount.phiTail j far]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le far
    rw [Nat.add_comm]
    simp [markNat]

/-- The chart's integer numerator represents the full real 39-trial comparison,
including the endpoints of the represented probability interval. -/
theorem bernstein_eq (w : Witness) (rangeProb : w.prob ≤ scale) :
    (Cap77WidthChart.bernstein w : ℝ) = Cap79Prefix.binomial 39 (prob w) UpperCount.phi := by
  let D : ℝ := scale
  let a : ℝ := w.prob
  have nonzero : D ≠ 0 := by norm_num [D,scale]
  have hp : (prob w : ℝ) = a / D := by simp [prob,a,D]
  have complement : 1-(prob w : ℝ) = (D-a)/D := by rw [hp,sub_div,div_self nonzero]
  let coeff (j : ℕ) := (markNat j:ℝ)*(Nat.choose 39 j:ℝ)*a^j*(D-a)^(39-j)
  let term (j : ℕ) := (Nat.choose 39 j:ℝ)*(prob w : ℝ)^j*(1-(prob w : ℝ))^(39-j)*UpperCount.phi j
  have numeratorEq : ((numerator w.prob:ℕ):ℝ) = ∑ j ∈ range 8, coeff j := by
    unfold numerator
    rw [←List.sum_toFinset _ List.nodup_range]
    rw [show (List.range 8).toFinset = Finset.range 8 by decide]
    simp [coeff,a,D,Nat.cast_sub rangeProb]
  have coeffEq (j : ℕ) (hj : j ∈ range 8) : coeff j / (1000000*D^39) = term j := by
    have exp : j+(39-j) = 39 := by have := mem_range.mp hj; omega
    have pw : D^39 = D^j*D^(39-j) := by rw [←pow_add,exp]
    unfold coeff term
    rw [markCoefficient,complement,hp,div_pow,div_pow,pw]
    field_simp
  calc
    (Cap77WidthChart.bernstein w : ℝ) = (∑ j ∈ range 8, coeff j)/(1000000*D^39) := by
      unfold Cap77WidthChart.bernstein
      push_cast
      rw [numeratorEq]
    _ = ∑ j ∈ range 8, term j := by rw [Finset.sum_div]; exact sum_congr rfl coeffEq
    _ = _ := by
      change (∑ j ∈ range 8, term j) = ∑ j ∈ range 40, term j
      apply Finset.sum_subset (Finset.range_mono (by decide : 8 ≤ 40))
      intro j _ outside
      have h : 8 ≤ j := by simpa using outside
      simp [term,UpperCount.phiTail j h]

/-- The published chart exposes `prob w ≤ 1` at a reached leaf. -/
theorem bernstein_eq_of_prob (w : Witness) (rangeProb : prob w ≤ 1) :
    (Cap77WidthChart.bernstein w : ℝ) = Cap79Prefix.binomial 39 (prob w) UpperCount.phi := by
  have : (w.prob : ℚ) ≤ scale := (div_le_one (by decide : (0:ℚ) < scale)).mp rangeProb
  exact bernstein_eq w (by exact_mod_cast this)

end TriangleFreeTransition.Cap77WidthMeasure
