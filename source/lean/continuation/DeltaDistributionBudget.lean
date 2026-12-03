import Mathlib

namespace TriangleFreeTransition.DeltaCount

noncomputable abbrev activity : ℝ := (1159/250)
noncomputable abbrev markBound : ℝ := (431/2500)
noncomputable abbrev growthTime : ℝ := 53/24
noncomputable abbrev momentTime : ℝ := (243/100)
noncomputable abbrev rate : ℝ := (2421/40000)
noncomputable abbrev growthCost : ℝ := (29619/50000)
noncomputable abbrev smallCost : ℝ := (8963/250000)
noncomputable abbrev maxCost : ℝ := (39611/250000)
noncomputable abbrev prefactor : ℝ := (14321/6250)

private lemma exp_growth : Real.exp growthTime ≤ (9101/1000) := by
  have e := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 53
  have eq : (Real.exp growthTime)^24 = (Real.exp 1)^53 := by
    rw [←Real.exp_natCast_mul, ←Real.exp_natCast_mul]
    norm_num [growthTime]
  by_contra! big
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (9101/1000)) big.le 24
  rw [eq] at lo
  norm_num at e lo
  linarith only [e,lo]

theorem rateTime : rate * Real.exp momentTime ≤ 11/16 := by
  have e := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 243
  have eq : (Real.exp momentTime)^100 = (Real.exp 1)^243 := by
    rw [←Real.exp_natCast_mul, ←Real.exp_natCast_mul]
    norm_num [momentTime]
  have h : Real.exp momentTime ≤ (1135891/100000) := by
    by_contra! big
    have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1135891/100000)) big.le 100
    rw [eq] at lo
    norm_num at e lo
    linarith only [e,lo]
  dsimp [rate]
  linarith only [h]

theorem growthBudget (q d : ℕ)
    (near : (45 ≤ q ∧ d+4 ≤ 2*q) ∨ (q=44 ∧ d≤83)) :
    Real.exp growthTime*activity ≤
      (1+growthTime)*q-d-d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  dsimp only [activity,growthCost,markBound,growthTime]
  rcases near with ⟨hq,hd⟩ | ⟨rfl,hd⟩
  · have q0 : (45:ℝ) ≤ q := by exact_mod_cast hq
    have d0 : (d:ℝ)+4 ≤ 2*q := by exact_mod_cast hd
    linarith only [show Real.exp (53/24:ℝ) ≤ (9101/1000) from exp_growth,q0,d0]
  · have d0 : (d:ℝ) ≤ 83 := by exact_mod_cast hd
    linarith only [show Real.exp (53/24:ℝ) ≤ (9101/1000) from exp_growth,d0]

theorem fullBudget (q d : ℕ)
    (near : (45 ≤ q ∧ d+3 ≤ 2*q) ∨ (q=44 ∧ d≤84)) :
    0 < (1+growthTime)*q-d-d/activity*(growthCost+(growthTime-growthCost)*markBound) := by
  dsimp only [activity,growthCost,markBound,growthTime]
  rcases near with ⟨hq,hd⟩ | ⟨rfl,hd⟩
  · have q0 : (45:ℝ) ≤ q := by exact_mod_cast hq
    have d0 : (d:ℝ)+3 ≤ 2*q := by exact_mod_cast hd
    linarith only [q0,d0]
  · have d0 : (d:ℝ) ≤ 84 := by exact_mod_cast hd
    linarith only [d0]

noncomputable def mixture (d : ℕ) : ℝ :=
  (1-markBound)*(1+smallCost/activity)^d + markBound*(1+maxCost/activity)^d

private lemma mix_mono {m n : ℕ} (h : m ≤ n) : mixture m ≤ mixture n := by
  unfold mixture
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [smallCost,activity]) h) (by norm_num [markBound]))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [maxCost,activity]) h) (by norm_num [markBound]))

private lemma mix_step (n : ℕ) : mixture (n+2) ≤ mixture n * Real.exp (rate*(momentTime-1)) := by
  have b : (1+maxCost/activity)^2 ≤ Real.exp (rate*(momentTime-1)) := by
    dsimp only [rate,momentTime,maxCost,activity]
    linarith only [Real.add_one_le_exp (((2421/40000):ℝ)*((243/100)-1))]
  have a : (1+smallCost/activity)^2 ≤ (1+maxCost/activity)^2 := by norm_num [smallCost,activity,maxCost]
  unfold mixture
  rw [add_mul,pow_add,pow_add]
  simpa only [←mul_assoc] using add_le_add
    (mul_le_mul_of_nonneg_left (a.trans b)
      (show 0 ≤ (1-markBound)*(1+smallCost/activity)^n by norm_num [markBound,smallCost,activity]))
    (mul_le_mul_of_nonneg_left b
      (show 0 ≤ markBound*(1+maxCost/activity)^n by norm_num [markBound,maxCost,activity]))

private lemma base45 : prefactor/markBound*mixture 86 ≤ Real.exp (rate*(1367/20)) := by
  have e := Real.sum_le_exp_of_nonneg (show 0 ≤ rate*(1367/20) by norm_num [rate]) 17
  apply le_trans _ e
  norm_num [prefactor,markBound,mixture,smallCost,maxCost,activity,rate,Finset.sum_range_succ,Nat.factorial]

private lemma base44 : prefactor/markBound*mixture 83 ≤ Real.exp (rate*(1698/25)) := by
  have e := Real.sum_le_exp_of_nonneg (show 0 ≤ rate*(1698/25) by norm_num [rate]) 17
  apply le_trans _ e
  norm_num [prefactor,markBound,mixture,smallCost,maxCost,activity,rate,Finset.sum_range_succ,Nat.factorial]

private lemma mix_iter (n : ℕ) :
    prefactor/markBound*mixture (86+2*n) ≤ Real.exp (rate*((1367/20)+(momentTime-1)*(n:ℝ))) := by
  induction n with
  | zero => simpa using base45
  | succ n ih =>
    rw [show 86+2*(n+1) = (86+2*n)+2 by omega]
    have st := mul_le_mul_of_nonneg_left (mix_step (86+2*n)) (show 0 ≤ prefactor/markBound by norm_num [prefactor,markBound])
    have h := mul_le_mul_of_nonneg_right ih (Real.exp_pos (rate*(momentTime-1))).le
    rw [←Real.exp_add] at h
    rw [Nat.cast_succ]
    convert (st.trans (by simpa [mul_assoc] using h)) using 1
    congr 1
    ring

theorem momentBudget (q d : ℕ) (near : (45 ≤ q ∧ d+4 ≤ 2*q) ∨ (q=44 ∧ d≤83)) :
    prefactor * Real.exp (-rate*((1+momentTime)*q-d)) * mixture d ≤ markBound := by
  have rp : 0 ≤ rate := by norm_num [rate]
  have cmp : prefactor/markBound*mixture d ≤ Real.exp (rate*((1+momentTime)*(q:ℝ)-d)) := by
    rcases near with ⟨hq,hd⟩ | ⟨rfl,hd⟩
    · let n := q-45
      have eq : q=45+n := by dsimp [n]; omega
      have d0 : d≤86+2*n := by omega
      have qR : (q:ℝ)=45+(n:ℝ) := by exact_mod_cast eq
      have dR : (d:ℝ)≤86+2*(n:ℝ) := by exact_mod_cast d0
      exact (mul_le_mul_of_nonneg_left (mix_mono d0) (by norm_num [prefactor,markBound])).trans
        ((mix_iter n).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [qR,dR]) rp)))
    · have dR : (d:ℝ) ≤ 83 := by exact_mod_cast hd
      exact (mul_le_mul_of_nonneg_left (mix_mono hd) (by norm_num [prefactor,markBound])).trans
        (base44.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num [momentTime]; linarith only [dR]) rp)))
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  dsimp only [prefactor,markBound] at cmp ⊢
  linarith only [cmp]

end TriangleFreeTransition.DeltaCount
