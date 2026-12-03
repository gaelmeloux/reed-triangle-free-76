import Mathlib

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset
variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

private noncomputable def charge (t : ℝ) (A : Finset C) (c : C) : ℝ :=
  if c ∈ A then (1 + t / A.card) / A.card else 0

private noncomputable def keep (A : Finset C) (c : C) : ℝ := ((A.erase c).card : ℝ) / A.card

private lemma charge_nonneg {t : ℝ} (ht : 0 ≤ t) (A : Finset C) (c : C) :
    0 ≤ charge t A c := by unfold charge; split <;> positivity

private lemma keep_nonneg (A : Finset C) (c : C) : 0 ≤ keep A c := by
  unfold keep; positivity

private lemma exponential_keep {t : ℝ} (ht : 2 ≤ t) (A : Finset C) (c : C)
    (pos : 0 < A.card) (h : ¬ (c ∈ A ∧ A.card = 1)) :
    Real.exp (-charge t A c) ≤ keep A c := by
  by_cases hc : c ∈ A
  · have enough : 2 ≤ A.card := by
      have ne : A.card ≠ 1 := fun e => h ⟨hc,e⟩
      omega
    have hm : (2 : ℝ) ≤ A.card := by exact_mod_cast enough
    have hp : 0 < (A.card : ℝ) := by positivity
    have hq : 0 < (A.card : ℝ) - 1 := by linarith
    have ratio : (A.card : ℝ) / (A.card - 1) ≤ 1 + (1 + t / A.card) / A.card := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) (show 0 ≤ (A.card : ℝ) - 1 by linarith)]
    have expbound := ratio.trans (Real.add_one_le_exp ((1 + t / A.card) / A.card) |>.trans_eq' (add_comm ..))
    rw [charge, ite_eq_left hc, Real.exp_neg, keep, card_erase_of_mem hc, Nat.cast_sub (by omega), Nat.cast_one]
    rw [inv_le_comm₀ (Real.exp_pos _) (div_pos hq hp), inv_div]
    exact expbound
  · simp [charge,keep,hc,(Nat.cast_ne_zero.mpr pos.ne' : (A.card : ℝ) ≠ 0)]

private lemma one_colour_bound (U : Finset I) (L : I → Finset C) {t : ℝ} (ht : 2 ≤ t)
    (positive : ∀ i ∈ U, 0 < (L i).card) (c : C) :
    1 + t - ∑ i ∈ U, charge t (L i) c ≤ Real.exp t * ∏ i ∈ U, keep (L i) c := by
  by_cases blocked : ∃ i ∈ U, c ∈ L i ∧ (L i).card = 1
  · obtain ⟨i,hi,hc,hs⟩ := blocked
    have sub := single_le_sum (f := fun j => charge t (L j) c)
       (fun j _ => charge_nonneg (by linarith : 0 ≤ t) (L j) c) hi
    have ch : charge t (L i) c = 1 + t := by simp [charge,hc,hs]
    rw [ch] at sub
    have nonneg := Finset.prod_nonneg (s := U) (fun i _ => keep_nonneg (L i) c)
    exact le_trans (by linarith : 1 + t - ∑ i ∈ U, charge t (L i) c ≤ 0)
      (mul_nonneg (Real.exp_pos _).le nonneg)
  · have each (i) (hi : i ∈ U) := exponential_keep ht (L i) c (positive i hi) (fun h => blocked ⟨i,hi,h⟩)
    have product := Finset.prod_le_prod₀ (fun i (_ : i ∈ U) => (Real.exp_pos (-charge t (L i) c)).le) each
    rw [← Real.exp_sum, sum_neg_distrib] at product
    calc 1 + t - ∑ i ∈ U, charge t (L i) c ≤ Real.exp (t - ∑ i ∈ U, charge t (L i) c) := by
           linarith [Real.add_one_le_exp (t - ∑ i ∈ U, charge t (L i) c)]
         _ = Real.exp t * Real.exp (-(∑ i ∈ U, charge t (L i) c)) := by rw [sub_eq_add_neg,Real.exp_add]
         _ ≤ _ := mul_le_mul_of_nonneg_left product (Real.exp_pos _).le

/-- Unnormalised coupon inequality for arbitrary finite lists, including empty lists.
The second term counts configurations with one neighbour deleted. -/
theorem starProductBound (U : Finset I) (L : I → Finset C) {t : ℝ} (ht : 2 ≤ t) :
    ((1 + t) * Fintype.card C - U.card) * (∏ i ∈ U, ((L i).card : ℝ)) ≤
    Real.exp t * (∑ c : C, ∏ i ∈ U, (((L i).erase c).card : ℝ)) +
    t * ∑ j ∈ U, ∏ i ∈ U.erase j, ((L i).card : ℝ) := by
  classical
  let M := ∏ i ∈ U, ((L i).card : ℝ)
  have ht0 : 0 ≤ t := by linarith
  by_cases ok : ∀ i ∈ U, 0 < (L i).card
  · have mpos : 0 < M := Finset.prod_pos (fun i hi => Nat.cast_pos.mpr (ok i hi))
    have total (i) (hi : i ∈ U) : ∑ c : C, charge t (L i) c = 1 + t / (L i).card := by
      have hp : (0 : ℝ) < (L i).card := Nat.cast_pos.mpr (ok i hi)
      simp [charge]
      field_simp
    have sumBound := sum_le_sum (s := (univ : Finset C)) (fun c _ => one_colour_bound U L ht ok c)
    rw [sum_sub_distrib, sum_comm, sum_congr rfl total, ← mul_sum] at sumBound
    simp only [sum_const, nsmul_eq_mul, card_univ, sum_add_distrib, mul_one] at sumBound
    have scaleKeeps (c : C) :
        (∏ i ∈ U, keep (L i) c) * M = ∏ i ∈ U, (((L i).erase c).card : ℝ) := by
      unfold M
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun i hi => div_mul_cancel₀ _ ((Nat.cast_pos.mpr (ok i hi) : (0:ℝ) < _).ne'))
    have scaleErases (j) (hj : j ∈ U) :
        t / (L j).card * M = t * ∏ i ∈ U.erase j, ((L i).card : ℝ) := by
      dsimp [M]
      rw [← mul_prod_erase U (fun i => ((L i).card : ℝ)) hj, ← mul_assoc, div_mul_cancel₀]
      exact (Nat.cast_pos.mpr (ok j hj) : (0:ℝ) < _).ne'
    have a : (∑ c, ∏ i ∈ U, keep (L i) c) * M = ∑ c : C, ∏ i ∈ U, (((L i).erase c).card : ℝ) := by
      rw [sum_mul]; exact sum_congr rfl (fun c _ => scaleKeeps c)
    have b : (∑ j ∈ U, t / (L j).card) * M = t * ∑ j ∈ U, ∏ i ∈ U.erase j, ((L i).card : ℝ) := by
      rw [sum_mul, mul_sum]; exact sum_congr rfl scaleErases
    change _ * M ≤ _
    rw [← a, ← b]
    nlinarith [mul_le_mul_of_nonneg_right sumBound mpos.le]
  · push Not at ok
    obtain ⟨i,hi,h⟩ := ok
    have empty : (L i).card = 0 := by omega
    have zero := prod_eq_zero (f := fun j => ((L j).card : ℝ)) hi (show ((L i).card : ℝ) = 0 by simp [empty])
    rw [zero, mul_zero]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (sum_nonneg (fun c _ => prod_nonneg (fun i _ => Nat.cast_nonneg _))))
      (mul_nonneg ht0 (sum_nonneg (fun j _ => prod_nonneg (fun i _ => Nat.cast_nonneg _))))

end TriangleFreeTransition
