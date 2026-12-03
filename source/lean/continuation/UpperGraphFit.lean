import LaplaceLocal
import UpperCount

namespace TriangleFreeTransition.UpperCount

/-- Upper rational charges for the six small lists; the existing charge suffices from size eight. -/
noncomputable def charge (t : ℝ) (n : ℕ) : ℝ :=
  if n < 8 then
    match n with
    | 2 => 0.77258873
    | 3 => 0.64918598
    | 4 => 0.60291316
    | 5 => 0.57858879
    | 6 => 0.56357605
    | 7 => 0.55338332
    | _ => t
  else listRemainder t n

theorem chargeOne (t : ℝ) : charge t 1 = t := rfl

theorem chargeNonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ charge t n := by
  by_cases small : n < 8
  · interval_cases n <;> norm_num [charge]; assumption
  · simpa only [charge, ite_eq_right small] using listRemainder_nonneg ht hn

set_option maxHeartbeats 2000000 in
theorem chargeSurvival (t : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-((1+charge t n/n)/n)) ≤ ((n:ℝ)-1)/n := by
  by_cases small : n < 8
  · interval_cases n <;>
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num),inv_div] <;>
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [charge]) 15) <;>
      norm_num [charge,Finset.sum_range_succ,Nat.factorial]
  · simpa only [charge, ite_eq_right small] using remainderSurvival t n hn

private theorem chargeTail (t : ℝ) {n : ℕ} (hn : 8 ≤ n) : charge t n ≤ 0.54614 := by
  simp only [charge, ite_eq_right (show ¬n < 8 by omega), listRemainder,
    ite_eq_right (show n ≠ 1 by omega)]
  change 1/2 + 1/(3*(n:ℝ)) + 1/(4*(n:ℝ)*((n:ℝ)-1)) ≤ 0.54614
  have hs : (8:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u,hu,eq⟩ := le_iff_exists_nonneg_add.mp hs
  rw [←eq, show (8:ℝ)+u-1 = 7+u by ring, ←sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem growthEnvelope (n : ℕ) (hn : 1 ≤ n) :
    charge growthTime n ≤ growthCost + (growthTime - growthCost) * w n := by
  by_cases small : n < 8
  · interval_cases n <;> norm_num [charge, w, growthCost, growthTime]
  · have h := wNonneg n
    have bound := chargeTail growthTime (by omega : 8 ≤ n)
    dsimp only [growthCost, growthTime] at *
    linarith only [h, bound]

set_option maxHeartbeats 2000000 in
theorem momentEnvelope (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * (Real.exp (rate * charge momentTime n / n) - 1) ≤
      smallCost + (maxCost - smallCost) * w n := by
  by_cases small : n < 8
  · have x0 : 0 ≤ rate * charge momentTime n / (n:ℝ) :=
      div_nonneg (mul_nonneg (by norm_num [rate])
        (chargeNonneg (by norm_num [momentTime]) hn)) (Nat.cast_nonneg _)
    have x1 : rate * charge momentTime n / (n:ℝ) ≤ 1 := by
      interval_cases n <;> norm_num [charge, rate, momentTime]
    have tay := Real.exp_bound' x0 x1 (n := 8) (by decide)
    interval_cases n <;>
      norm_num [charge, w, rate, momentTime, smallCost, maxCost,
        Finset.sum_range_succ, Nat.factorial] at tay ⊢ <;> linarith only [tay]
  · have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have eight : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    let x : ℝ := rate * charge momentTime n / n
    have cn := chargeNonneg (show 0 ≤ momentTime by norm_num [momentTime]) hn
    have ct := chargeTail momentTime (show 8 ≤ n by omega)
    have x0 : 0 ≤ x := by dsimp [x, rate]; positivity
    have x1 : x ≤ 0.008 := by
      dsimp only [x, rate]
      apply (div_le_iff₀ np).mpr
      linarith only [ct, eight]
    have tay := Real.exp_bound' x0 (by linarith : x ≤ 1) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at tay
    have xx := mul_le_mul_of_nonneg_right x1 x0
    have xxx := mul_le_mul_of_nonneg_right x1 (mul_nonneg x0 x0)
    have poly : Real.exp x - 1 ≤ 1.005*x := by nlinarith only [tay, xx, xxx]
    have eq : (n:ℝ)*x = rate * charge momentTime n := by dsimp [x]; field_simp
    have upper := mul_le_mul_of_nonneg_left poly np.le
    change (n:ℝ) * (Real.exp x - 1) ≤ _
    dsimp only [smallCost, maxCost]
    dsimp only [rate] at eq
    nlinarith only [upper, eq, ct, wNonneg n]

end TriangleFreeTransition.UpperCount
