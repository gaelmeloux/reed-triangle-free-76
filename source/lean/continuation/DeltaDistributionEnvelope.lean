import DeltaDistributionBudget
import LaplaceLocal

namespace TriangleFreeTransition.DeltaCount
open Finset

noncomputable def mark (n : ℕ) : ℝ := if n=0 then 0 else (3/16:ℝ)^(n-1)

theorem markNonneg (n : ℕ) : 0 ≤ mark n := by unfold mark; split <;> positivity
theorem markLeOne (n : ℕ) : mark n ≤ 1 := by
  unfold mark
  split
  · norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Rational improvements at sizes three and four suffice; at every other size
the original proved rational charge still applies. -/
noncomputable def charge (t : ℝ) (n : ℕ) : ℝ :=
  if n=3 then 0.649186 else if n=4 then 0.6029132 else listRemainder t n

theorem chargeOne (t : ℝ) : charge t 1 = t := by simp [charge,listRemainder_one]

private theorem chargeTwo (t : ℝ) : charge t 2 = 19/24 := by
  change 1/2 + 1/(3*2) + 1/(4*2*(2-1)) = (19/24 : ℝ)
  norm_num

private theorem chargeThree (t : ℝ) : charge t 3 = 0.649186 := by simp [charge]
private theorem chargeFour (t : ℝ) : charge t 4 = 0.6029132 := by norm_num [charge]

theorem chargeNonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ charge t n := by
  unfold charge
  split <;> first | positivity | split <;> first | positivity | exact listRemainder_nonneg ht hn

theorem chargeSurvival (t : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-((1+charge t n/n)/n)) ≤ ((n:ℝ)-1)/n := by
  by_cases n3 : n=3
  · subst n
    simp only [charge,ite_true,Nat.cast_ofNat]
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num),inv_div]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (1+0.649186/3)/3 by norm_num) 12
    apply le_trans _ h
    norm_num [Finset.sum_range_succ,Nat.factorial]
  by_cases n4 : n=4
  · subst n
    simp only [charge,show (4:ℕ) ≠ 3 by decide,ite_false,ite_true,Nat.cast_ofNat]
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num),inv_div]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (1+0.6029132/4)/4 by norm_num) 12
    apply le_trans _ h
    norm_num [Finset.sum_range_succ,Nat.factorial]
  simpa only [charge,ite_eq_right n3,ite_eq_right n4] using remainderSurvival t n hn

private lemma chargeTail (t : ℝ) {n : ℕ} (hn : 5 ≤ n) : charge t n ≤ 0.58 := by
  simp only [charge, listRemainder, ite_eq_right (show n ≠ 3 by omega), ite_eq_right (show n ≠ 4 by omega),
    ite_eq_right (show n ≠ 1 by omega)]
  change 1/2 + 1/(3*(n:ℝ)) + 1/(4*(n:ℝ)*((n:ℝ)-1)) ≤ 0.58
  have hs : (5:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u,hu,eq⟩ := le_iff_exists_nonneg_add.mp hs
  rw [←eq, show (5:ℝ)+u-1 = 4+u by ring, ←sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem growthEnvelope (n : ℕ) (hn : 1 ≤ n) :
    charge growthTime n ≤ growthCost+(growthTime-growthCost)*mark n := by
  by_cases small : n<5
  · interval_cases n <;> norm_num [chargeOne,chargeTwo,chargeThree,chargeFour,mark,growthCost,growthTime]
  · exact (chargeTail _ (by omega : 5 ≤ n)).trans (by
      have h := markNonneg n
      dsimp [growthCost,growthTime]
      linarith only [h])

theorem momentEnvelope (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(Real.exp (rate*charge momentTime n/n)-1) ≤ smallCost+(maxCost-smallCost)*mark n := by
  by_cases small : n<5
  · have x0 : 0 ≤ rate*charge momentTime n/(n:ℝ) := by
      exact div_nonneg (mul_nonneg (by norm_num [rate])
        (chargeNonneg (by norm_num [momentTime]) hn)) (Nat.cast_nonneg _)
    have x1 : rate*charge momentTime n/(n:ℝ) ≤ 1 := by
      interval_cases n <;> norm_num [chargeOne,chargeTwo,chargeThree,chargeFour,rate,momentTime]
    have tay := Real.exp_bound' x0 x1 (n := 8) (by decide)
    interval_cases n <;>
      norm_num [chargeOne,chargeTwo,chargeThree,chargeFour,rate,momentTime,smallCost,maxCost,
        mark,Finset.sum_range_succ,Nat.factorial] at tay ⊢ <;> linarith only [tay]
  · have hp : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    have five : (5:ℝ)≤n := by exact_mod_cast (show 5≤n by omega)
    let x : ℝ := rate*charge momentTime n/n
    have cn := chargeNonneg (show 0 ≤ momentTime by norm_num [momentTime]) hn
    have ct := chargeTail momentTime (show 5≤n by omega)
    have x0 : 0≤x := by dsimp [x,rate]; positivity
    have x1 : x≤0.008 := by
      dsimp only [x,rate]
      apply (div_le_iff₀ hp).mpr
      linarith only [ct,five]
    have tay := Real.exp_bound' x0 (by linarith : x≤1) (n:=3) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at tay
    have xx : x*x ≤ 0.008*x := mul_le_mul_of_nonneg_right x1 x0
    have xxx : x*x*x ≤ 0.008*(x*x) := by nlinarith only [mul_le_mul_of_nonneg_right x1 (mul_nonneg x0 x0)]
    have poly : Real.exp x-1 ≤ 1.005*x := by nlinarith only [tay,xx,xxx]
    have eq : (n:ℝ)*x=rate*charge momentTime n := by dsimp [x]; field_simp
    have m := markNonneg n
    have upper := mul_le_mul_of_nonneg_left poly hp.le
    change (n:ℝ)*(Real.exp x-1) ≤ _
    dsimp only [smallCost,maxCost]
    dsimp only [rate] at eq
    nlinarith only [upper,eq,ct,m]

end TriangleFreeTransition.DeltaCount
