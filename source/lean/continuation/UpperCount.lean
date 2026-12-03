import Mathlib

namespace TriangleFreeTransition.UpperCount

noncomputable abbrev activity : ℝ := 578/125
noncomputable abbrev markBound : ℝ := 4213/25000
noncomputable abbrev growthTime : ℝ := 44081/20000
noncomputable abbrev momentTime : ℝ := 15171/6250
noncomputable abbrev gamma : ℝ := 2206/3125
noncomputable abbrev rate : ℝ := 1557781/25000000
noncomputable abbrev growthCost : ℝ := 275657/500000
noncomputable abbrev smallCost : ℝ := 342629/10000000
noncomputable abbrev maxCost : ℝ := 16329/100000
noncomputable abbrev prefactor : ℝ := 5813/2500

/-- A mark supported on the seven smallest positive list sizes. -/
noncomputable def w : ℕ → ℝ
  | 1 => 1
  | 2 => 0.133884
  | 3 => 0.059219
  | 4 => 0.031221
  | 5 => 0.016503
  | 6 => 0.007420
  | 7 => 0.002358
  | _ => 0

/-- The affine continuation from list sizes one and two makes a convex majorant. -/
noncomputable def phi : ℕ → ℝ
  | 0 => 1.866116
  | n + 1 => w (n + 1)

theorem wTail (n : ℕ) (hn : 8 ≤ n) : w n = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

theorem wNonneg (n : ℕ) : 0 ≤ w n := by
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [w]
  · rw [wTail n (by omega)]

theorem wLeOne (n : ℕ) : w n ≤ 1 := by
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [w]
  · rw [wTail n (by omega)]
    norm_num

theorem wLePhi (n : ℕ) : w n ≤ phi n := by
  cases n with
  | zero => norm_num [w,phi]
  | succ => exact le_rfl

theorem phiTail (n : ℕ) (hn : 8 ≤ n) : phi n = 0 := by
  cases n with
  | zero => omega
  | succ n => exact wTail _ hn

theorem phiConvex : Monotone (fun n : ℕ => phi (n + 1) - phi n) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [phi,w]
  · simp only [phiTail _ (show 8 ≤ n by omega), phiTail _ (show 8 ≤ n+1 by omega),
      phiTail _ (show 8 ≤ n+1+1 by omega), sub_self, le_rfl]

/-- Bounding the exponential at a quarter of each time keeps Taylor terms small. -/
private theorem expGrowth : Real.exp growthTime ≤ 9.06165 := by
  have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ growthTime / 4)
    (by norm_num [growthTime] : growthTime / 4 ≤ 1) (n := 15) (by decide)
  have b : Real.exp (growthTime / 4) ≤ 1.73500883 := by
    norm_num [growthTime,Finset.sum_range_succ,Nat.factorial] at h ⊢
    linarith only [h]
  have p := pow_le_pow_left₀ (Real.exp_pos _).le b 4
  rw [← Real.exp_natCast_mul] at p
  convert p.trans (by norm_num : (1.73500883 : ℝ)^4 ≤ 9.06165) using 1
  congr 1
  ring

theorem rateTime : rate * Real.exp momentTime ≤ gamma := by
  have h := Real.exp_bound' (by norm_num [momentTime] : (0 : ℝ) ≤ momentTime / 4)
    (by norm_num [momentTime] : momentTime / 4 ≤ 1) (n := 15) (by decide)
  have b : Real.exp (momentTime / 4) ≤ 1.83462482 := by
    norm_num [momentTime,Finset.sum_range_succ,Nat.factorial] at h ⊢
    linarith only [h]
  have p := pow_le_pow_left₀ (Real.exp_pos _).le b 4
  rw [← Real.exp_natCast_mul, show (4:ℕ) * (momentTime / 4) = momentTime by norm_num] at p
  dsimp only [rate,gamma]
  linarith only [p]

theorem fullBudget (d : ℕ) (hd : d ≤ 85) :
    0 < (1 + growthTime)*44 - d - d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  have b : (d : ℝ) ≤ 85 := by exact_mod_cast hd
  dsimp only [growthTime,activity,growthCost,markBound]
  linarith only [b]

theorem growthBudget (d : ℕ) (hd : d < 85) :
    Real.exp growthTime*activity ≤
      (1 + growthTime)*44 - d - d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  have b : (d : ℝ) ≤ 84 := by exact_mod_cast (show d ≤ 84 by omega)
  have e := expGrowth
  dsimp only [activity,growthCost,markBound,growthTime] at e ⊢
  linarith only [b,e]

noncomputable def mixture (d : ℕ) : ℝ :=
  (1-markBound)*(1+smallCost/activity)^d + markBound*(1+maxCost/activity)^d

private theorem mixtureMono {m n : ℕ} (h : m ≤ n) : mixture m ≤ mixture n := by
  unfold mixture
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [smallCost,activity]) h)
       (by norm_num [markBound]))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [maxCost,activity]) h)
       (by norm_num [markBound]))

private theorem baseMoment : prefactor/markBound * mixture 84 ≤
    Real.exp (rate*((1+momentTime)*44-84)) := by
  have e := Real.sum_le_exp_of_nonneg
    (show 0 ≤ rate*((1+momentTime)*44-84) by norm_num [rate,momentTime]) 20
  apply le_trans _ e
  norm_num [prefactor,markBound,mixture,smallCost,maxCost,activity,rate,momentTime,
    Finset.sum_range_succ,Nat.factorial]

theorem momentBudget (d : ℕ) (hd : d < 85) :
    prefactor * Real.exp (-rate*((1+momentTime)*44-d)) * mixture d ≤ markBound := by
  have h : d ≤ 84 := by omega
  have b : (d : ℝ) ≤ 84 := by exact_mod_cast h
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_left b ((1+momentTime)*44)) (by norm_num [rate] : 0 ≤ rate))
  have cmp : prefactor/markBound * mixture d ≤
      Real.exp (rate*((1+momentTime)*44-d)) :=
    (mul_le_mul_of_nonneg_left (mixtureMono h) (by norm_num [prefactor,markBound])).trans
      (baseMoment.trans e)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  dsimp only [prefactor,markBound] at cmp ⊢
  linarith only [cmp]

/-- The same invariant covers the neighbouring even cap with one fewer colour. -/
theorem fullBudget43 (d : ℕ) (hd : d ≤ 82) :
    0 < (1 + growthTime)*43 - d - d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  have b : (d : ℝ) ≤ 82 := by exact_mod_cast hd
  dsimp only [growthTime,activity,growthCost,markBound]
  linarith only [b]

theorem growthBudget43 (d : ℕ) (hd : d < 82) :
    Real.exp growthTime*activity ≤
      (1 + growthTime)*43 - d - d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  have b : (d : ℝ) ≤ 81 := by exact_mod_cast (show d ≤ 81 by omega)
  have e := expGrowth
  dsimp only [activity,growthCost,markBound,growthTime] at e ⊢
  linarith only [b,e]

theorem momentBudget43 (d : ℕ) (hd : d < 82) :
    prefactor * Real.exp (-rate*((1+momentTime)*43-d)) * mixture d ≤ markBound := by
  have base : prefactor/markBound * mixture 81 ≤ Real.exp (rate*((1+momentTime)*43-81)) := by
    have e := Real.sum_le_exp_of_nonneg
      (show 0 ≤ rate*((1+momentTime)*43-81) by norm_num [rate,momentTime]) 20
    apply le_trans _ e
    norm_num [prefactor,markBound,mixture,smallCost,maxCost,activity,rate,momentTime,
      Finset.sum_range_succ,Nat.factorial]
  have h : d ≤ 81 := by omega
  have b : (d : ℝ) ≤ 81 := by exact_mod_cast h
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_left b ((1+momentTime)*43)) (by norm_num [rate] : 0 ≤ rate))
  have cmp : prefactor/markBound * mixture d ≤ Real.exp (rate*((1+momentTime)*43-d)) :=
    (mul_le_mul_of_nonneg_left (mixtureMono h) (by norm_num [prefactor,markBound])).trans
      (base.trans e)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  dsimp only [prefactor,markBound] at cmp ⊢
  linarith only [cmp]

/-- The sub-full growth inequality with this chart already fails for q=43 at cap 83. -/
theorem cap83Control :
    (1+growthTime)*43 - 82 - 82/activity*(growthCost+(growthTime-growthCost)*markBound)
        < Real.exp growthTime * activity := by
  have e := Real.sum_le_exp_of_nonneg (show 0 ≤ growthTime by norm_num [growthTime]) 11
  norm_num [growthTime,Finset.sum_range_succ,Nat.factorial] at e
  dsimp only [growthTime,activity,growthCost,markBound]
  linarith only [e]

end TriangleFreeTransition.UpperCount
