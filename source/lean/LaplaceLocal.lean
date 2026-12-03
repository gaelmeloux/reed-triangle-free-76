import LaplaceEnvelope

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset
variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

private noncomputable def charge (t : ℝ) (A : Finset C) (c : C) : ℝ :=
  if c ∈ A then (1+listRemainder t A.card/A.card) / A.card else 0

private noncomputable def keep (A : Finset C) (c : C) : ℝ :=
  ((A.erase c).card : ℝ) / A.card

private lemma charge_nonneg {t : ℝ} (ht : 0 ≤ t) (A : Finset C) (c : C)
    (pos : 0 < A.card) : 0 ≤ charge t A c := by
  have hr := listRemainder_nonneg ht (n := A.card) (by omega)
  unfold charge
  split <;> positivity

private lemma keep_nonneg (A : Finset C) (c : C) : 0 ≤ keep A c := by
  unfold keep; positivity

private lemma charge_keep (t : ℝ) (A : Finset C) (c : C) (pos : 0 < A.card)
    (h : ¬ (c ∈ A ∧ A.card = 1)) :
    Real.exp (-charge t A c) ≤ keep A c := by
  by_cases hc : c ∈ A
  · have ne : A.card ≠ 1 := fun e => h ⟨hc,e⟩
    have hs : 2 ≤ A.card := by omega
    simpa [charge,hc,keep,card_erase_of_mem hc,Nat.cast_sub (by omega : 1 ≤ A.card)]
      using remainderSurvival t A.card hs
  · simp [charge,keep,hc,(Nat.cast_ne_zero.mpr pos.ne' : (A.card : ℝ) ≠ 0)]

private lemma remainder_one_colour (U : Finset I) (L : I → Finset C) {t : ℝ}
    (ht : 0 ≤ t) (pos : ∀ i ∈ U, 0 < (L i).card) (c : C) :
    1+t - ∑ i ∈ U, charge t (L i) c ≤ Real.exp t * ∏ i ∈ U, keep (L i) c := by
  by_cases blocked : ∃ i ∈ U, c ∈ L i ∧ (L i).card = 1
  · obtain ⟨i,hi,hc,hs⟩ := blocked
    have sub := single_le_sum (f := fun j => charge t (L j) c)
      (fun j hj => charge_nonneg ht (L j) c (pos j hj)) hi
    have ch : charge t (L i) c = 1+t := by simp [charge,hc,hs,listRemainder_one]
    rw [ch] at sub
    exact (sub_nonpos.mpr sub).trans
      (mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun i _ => keep_nonneg (L i) c)))
  · have each (i) (hi : i ∈ U) :=
      charge_keep t (L i) c (pos i hi) (fun h => blocked ⟨i,hi,h⟩)
    have product := prod_le_prod₀ (fun i (_ : i ∈ U) => (Real.exp_pos (-charge t (L i) c)).le) each
    rw [← Real.exp_sum, sum_neg_distrib] at product
    calc 1+t - ∑ i ∈ U, charge t (L i) c ≤ Real.exp (t - ∑ i ∈ U, charge t (L i) c) := by
           linarith [Real.add_one_le_exp (t - ∑ i ∈ U, charge t (L i) c)]
         _ = Real.exp t * Real.exp (-(∑ i ∈ U, charge t (L i) c)) := by
           rw [sub_eq_add_neg,Real.exp_add]
         _ ≤ _ := mul_le_mul_of_nonneg_left product (Real.exp_pos _).le

/-- A lower bound on the mean omitted-colour count with the full rational
list-size statistic retained for a subsequent Laplace estimate. -/
theorem listMeanBound (U : Finset I) (L : I → Finset C) {t : ℝ}
    (ht : 0 ≤ t) (pos : ∀ i ∈ U, 0 < (L i).card) :
    (1+t) * Fintype.card C - U.card - (∑ i ∈ U, listRemainder t (L i).card / ((L i).card:ℝ)) ≤
      Real.exp t * (∑ c : C, ∏ i ∈ U, (((L i).erase c).card:ℝ) / (L i).card) := by
  classical
  have total (i) (hi : i ∈ U) :
      ∑ c : C, charge t (L i) c = 1 + listRemainder t (L i).card/(L i).card := by
    have hp : (0:ℝ) < (L i).card := Nat.cast_pos.mpr (pos i hi)
    simp [charge]
    field_simp
  have sumBound := sum_le_sum (s := (univ : Finset C)) (fun c _ => remainder_one_colour U L ht pos c)
  rw [sum_sub_distrib,sum_comm,sum_congr rfl total,← mul_sum] at sumBound
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at sumBound
  unfold keep at sumBound
  linarith only [sumBound]

end TriangleFreeTransition
