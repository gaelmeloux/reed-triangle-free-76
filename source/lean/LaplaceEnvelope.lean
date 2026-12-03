import Mathlib

namespace TriangleFreeTransition
open Finset

private noncomputable def remainderProxy (s : ℝ) : ℝ :=
  1/2 + 1/(3*s) + 1/(4*s*(s-1))

/-- A rational replacement for the logarithmic loss of a non-singleton list.
A singleton pays the tangent parameter in full. -/
noncomputable def listRemainder (t : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then t else remainderProxy n

theorem listRemainder_one (t : ℝ) : listRemainder t 1 = t := by simp [listRemainder]

theorem listRemainder_nonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ listRemainder t n := by
  by_cases e : n = 1
  · simpa [e,listRemainder] using ht
  · have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    simp only [listRemainder, ite_eq_right e, remainderProxy]
    positivity

private lemma quartic_ratio {s : ℝ} (hs : 2 ≤ s) :
    let z := (1 + remainderProxy s/s)/s
    s/(s-1) ≤ 1+z+z^2/2+z^3/6+z^4/24 := by
  obtain ⟨u,hu,rfl⟩ := le_iff_exists_nonneg_add.mp hs
  dsimp only [remainderProxy]
  rw [show (2:ℝ)+u-1 = 1+u by ring, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem remainderSurvival (t : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-((1+listRemainder t n/n)/n)) ≤ ((n:ℝ)-1)/n := by
  have hs : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < (n:ℝ)-1 := by linarith
  let z := (1+remainderProxy n/n)/n
  have hz : 0 ≤ z := by dsimp [z,remainderProxy]; positivity
  have poly := Real.sum_le_exp_of_nonneg hz 5
  norm_num [sum_range_succ,Nat.factorial] at poly
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (div_pos hm hp),inv_div]
  simp only [listRemainder, ite_eq_right (show n ≠ 1 by omega)]
  exact (quartic_ratio hs).trans (by linarith only [poly])

private lemma proxy_large {s : ℝ} (hs : 7 ≤ s) : remainderProxy s ≤ 14/25 := by
  obtain ⟨u,hu,rfl⟩ := le_iff_exists_nonneg_add.mp hs
  dsimp only [remainderProxy]
  rw [show (7:ℝ)+u-1 = 6+u by ring, ←sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem remainderGrowth (n : ℕ) (hn : 1 ≤ n) :
    listRemainder (13/6) n ≤ 14/25 + (13/6-14/25)*(1/3:ℝ)^(n-1) := by
  by_cases small : n < 7
  · interval_cases n <;> norm_num [listRemainder,remainderProxy]
  · have hs : (7:ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
    rw [listRemainder, ite_eq_right (show n ≠ 1 by omega)]
    exact (proxy_large hs).trans (le_add_of_nonneg_right (by positivity))

private lemma laplaceKUpper :
    (2/3:ℝ)*Real.exp (-(19/8)) ≤ 6201/100000 := by
  have e := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 19/8 by norm_num) 15
  norm_num [sum_range_succ,Nat.factorial] at e
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [e]

private lemma proxy_le_one {s : ℝ} (hs : 2 ≤ s) : remainderProxy s ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := le_iff_exists_nonneg_add.mp hs
  dsimp only [remainderProxy]
  rw [show (2:ℝ)+u-1 = 1+u by ring, ←sub_nonneg]
  field_simp
  ring_nf
  positivity

private lemma laplaceRationalLarge {s : ℝ} (hs : 8 ≤ s) :
    let z := (6201/100000) * remainderProxy s/s
    s*(z+z^2/2+2*z^3/9) ≤ 173/5000 := by
  obtain ⟨u,hu,rfl⟩ := le_iff_exists_nonneg_add.mp hs
  dsimp only [remainderProxy]
  rw [show (8:ℝ)+u-1 = 7+u by ring, ←sub_nonneg]
  field_simp
  ring_nf
  positivity

/-- Laplace cost of one list, uniform over every positive integer size. -/
theorem remainderLaplace (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(Real.exp (((2/3)*Real.exp (-(19/8)))*listRemainder (19/8) n/n)-1) ≤
      173/5000 + (159/1000-173/5000)*(1/3:ℝ)^(n-1) := by
  have hs : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let z := (6201/100000) * listRemainder (19/8) n/n
  have hr := listRemainder_nonneg (by norm_num : (0:ℝ) ≤ 19/8) hn
  have hr' : listRemainder (19/8) n ≤ 19/8 := by
    by_cases e : n = 1
    · simp [e,listRemainder]
    · rw [listRemainder,ite_eq_right e]
      exact (proxy_le_one (by exact_mod_cast (show 2 ≤ n by omega))).trans (by norm_num)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 := by
    dsimp [z]
    rw [div_le_iff₀ hp]
    linarith only [hr',hs]
  have arg : ((2/3)*Real.exp (-(19/8)))*listRemainder (19/8) n/n ≤ z :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right laplaceKUpper hr) hp.le
  have tay := Real.exp_bound' hz hz' (n := 3) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at tay
  have expbound : Real.exp (((2/3)*Real.exp (-(19/8)))*listRemainder (19/8) n/n)-1 ≤
      z+z^2/2+2*z^3/9 := by linarith [Real.exp_le_exp.mpr arg]
  apply (mul_le_mul_of_nonneg_left expbound hp.le).trans
  by_cases small : n < 8
  · dsimp only [z]
    interval_cases n <;> norm_num [listRemainder,remainderProxy]
  · have h : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    dsimp only [z]
    rw [listRemainder, ite_eq_right (show n ≠ 1 by omega)]
    exact (laplaceRationalLarge h).trans (le_add_of_nonneg_right (by positivity))

end TriangleFreeTransition
