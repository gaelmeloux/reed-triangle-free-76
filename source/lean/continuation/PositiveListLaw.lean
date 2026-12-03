import LaplaceLocal
import CouponTransform
import SingletonVariance

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition.PositiveMark
open Finset
variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

variable (R : ℝ → ℕ → ℝ)

private noncomputable def charge (t : ℝ) (A : Finset C) (c : C) : ℝ :=
  if c ∈ A then (1+R t A.card/A.card) / A.card else 0

private noncomputable def keep (A : Finset C) (c : C) : ℝ :=
  ((A.erase c).card : ℝ) / A.card

variable (R0 : ∀ {t : ℝ}, 0 ≤ t → ∀ {n : ℕ}, 1 ≤ n → 0 ≤ R t n)
  (R1 : ∀ t, R t 1 = t)
  (survive : ∀ t (n : ℕ), 2 ≤ n → Real.exp (-((1+R t n/n)/n)) ≤ ((n:ℝ)-1)/n)

include R0 in
private lemma charge_nonneg {t : ℝ} (ht : 0 ≤ t) (A : Finset C) (c : C)
    (pos : 0 < A.card) : 0 ≤ charge R t A c := by
  have hr := R0 ht (n := A.card) (by omega)
  unfold charge
  split <;> positivity

private lemma keep_nonneg (A : Finset C) (c : C) : 0 ≤ keep A c := by
  unfold keep; positivity

include survive in
private lemma charge_keep (t : ℝ) (A : Finset C) (c : C) (pos : 0 < A.card)
    (h : ¬ (c ∈ A ∧ A.card = 1)) :
    Real.exp (-charge R t A c) ≤ keep A c := by
  by_cases hc : c ∈ A
  · have ne : A.card ≠ 1 := fun e => h ⟨hc,e⟩
    have hs : 2 ≤ A.card := by omega
    simpa [charge,hc,keep,card_erase_of_mem hc,Nat.cast_sub (by omega : 1 ≤ A.card)]
      using survive t A.card hs
  · simp [charge,keep,hc,(Nat.cast_ne_zero.mpr pos.ne' : (A.card : ℝ) ≠ 0)]

include R0 R1 survive in
private lemma remainder_one_colour (U : Finset I) (L : I → Finset C) {t : ℝ}
    (ht : 0 ≤ t) (pos : ∀ i ∈ U, 0 < (L i).card) (c : C) :
    1+t - ∑ i ∈ U, charge R t (L i) c ≤ Real.exp t * ∏ i ∈ U, keep (L i) c := by
  by_cases blocked : ∃ i ∈ U, c ∈ L i ∧ (L i).card = 1
  · obtain ⟨i,hi,hc,hs⟩ := blocked
    have sub := single_le_sum (f := fun j => charge R t (L j) c)
      (fun j hj => charge_nonneg R R0 ht (L j) c (pos j hj)) hi
    have ch : charge R t (L i) c = 1+t := by simp [charge,hc,hs,R1]
    rw [ch] at sub
    exact (sub_nonpos.mpr sub).trans
      (mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun i _ => keep_nonneg (L i) c)))
  · have each (i) (hi : i ∈ U) :=
      charge_keep R survive t (L i) c (pos i hi) (fun h => blocked ⟨i,hi,h⟩)
    have product := prod_le_prod₀ (fun i (_ : i ∈ U) => (Real.exp_pos (-charge R t (L i) c)).le) each
    rw [← Real.exp_sum, sum_neg_distrib] at product
    calc 1+t - ∑ i ∈ U, charge R t (L i) c ≤ Real.exp (t - ∑ i ∈ U, charge R t (L i) c) := by
           linarith [Real.add_one_le_exp (t - ∑ i ∈ U, charge R t (L i) c)]
         _ = Real.exp t * Real.exp (-(∑ i ∈ U, charge R t (L i) c)) := by
           rw [sub_eq_add_neg,Real.exp_add]
         _ ≤ _ := mul_le_mul_of_nonneg_left product (Real.exp_pos _).le

include R0 R1 survive in
/-- A lower bound on the mean omitted-colour count with the full rational
list-size statistic retained for a subsequent Laplace estimate. -/
theorem chargeMeanBound (U : Finset I) (L : I → Finset C) {t : ℝ}
    (ht : 0 ≤ t) (pos : ∀ i ∈ U, 0 < (L i).card) :
    (1+t) * Fintype.card C - U.card - (∑ i ∈ U, R t (L i).card / ((L i).card:ℝ)) ≤
      Real.exp t * (∑ c : C, ∏ i ∈ U, avoidCoupon (L i) c) := by
  classical
  have total (i) (hi : i ∈ U) :
      ∑ c : C, charge R t (L i) c = 1 + R t (L i).card/(L i).card := by
    have hp : (0:ℝ) < (L i).card := Nat.cast_pos.mpr (pos i hi)
    simp [charge]
    field_simp
  have sumBound := sum_le_sum (s := (univ : Finset C)) (fun c _ => remainder_one_colour R R0 R1 survive U L ht pos c)
  rw [sum_sub_distrib,sum_comm,sum_congr rfl total,← mul_sum] at sumBound
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at sumBound
  unfold avoidCoupon
  unfold keep at sumBound
  linarith only [sumBound]


omit [Fintype C] in
private theorem choicesSize (U : Finset I) (L : I → Finset C) :
    ((starChoices U L).card : ℝ) = ∏ i ∈ U, ((L i).card : ℝ) := by
  rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card),Nat.cast_prod]

include R0 R1 survive in
/-- A scalar charge envelope gives the unnormalized mean law, including vanishing lists. -/
theorem meanLaw (U : Finset I) (L : I → Finset C) (w : ℕ → ℝ) (t a b : ℝ) (ht : 0 ≤ t)
    (fit : ∀ n, 1 ≤ n → R t n ≤ a + b*w n) :
    ((1+t)*Fintype.card C-U.card-(∑ i ∈ U, 1/((L i).card:ℝ) * (a+b*w (L i).card))) *
      (∏ i ∈ U, ((L i).card:ℝ)) ≤ Real.exp t * (∑ g ∈ starChoices U L, (missCount g:ℝ)) := by
  classical
  by_cases pos : ∀ i ∈ U, 0 < (L i).card
  · have cost (i : I) (hi : i ∈ U) : R t (L i).card / (L i).card ≤
        1/((L i).card:ℝ) * (a+b*w (L i).card) :=
      (div_le_div_of_nonneg_right (fit _ (pos i hi)) (Nat.cast_nonneg _)).trans_eq (by ring)
    have bound := chargeMeanBound R R0 R1 survive U L ht pos
    have h := (sub_le_sub_left (sum_le_sum cost) _).trans bound
    rw [sumMissCount U L pos,choicesSize]
    exact (mul_le_mul_of_nonneg_right h (prod_nonneg (fun _ _ => Nat.cast_nonneg _))).trans_eq
      (by unfold starMean avoidCoupon; ring)
  · push Not at pos
    obtain ⟨i,hi,hn⟩ := pos
    rw [prod_eq_zero (f := fun j => ((L j).card:ℝ)) hi
      (show ((L i).card:ℝ) = 0 by simp [show (L i).card = 0 by omega]),mul_zero]
    positivity

include R0 R1 survive in
/-- A conditional estimate in terms of the miss mean yields the product law on raw list counts. -/
theorem weightedLaw (U : Finset I) (L : I → Finset C) (w : ℕ → ℝ)
    (t k γ c e P : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k) (hP : 0 ≤ P) (hγ : k * Real.exp t ≤ γ)
    (fit : ∀ n : ℕ, 1 ≤ n → (n:ℝ)*(Real.exp (k*R t n/n)-1) ≤ c+e*w n)
    (conditional : (∑ g ∈ starChoices U L, w (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ))*P*Real.exp (-γ*(∑ a, ∏ i ∈ U, avoidCoupon (L i) a))) :
    (∑ g ∈ starChoices U L, w (missCount g)) ≤ P*Real.exp (-k*((1+t)*Fintype.card C-U.card)) *
      ((∏ i ∈ U, ((L i).card:ℝ)) * ∏ i ∈ U, (1+1/((L i).card:ℝ)*(c+e*w (L i).card))) := by
  classical
  let B : ℝ := (1+t)*Fintype.card C-U.card
  let M := ∏ i ∈ U, ((L i).card:ℝ)
  let μ := ∑ a, ∏ i ∈ U, avoidCoupon (L i) a
  let loss i := R t (L i).card / ((L i).card:ℝ)
  let cost i := 1/((L i).card:ℝ)*(c+e*w (L i).card)
  change _ ≤ P*Real.exp (-k*B)*(M*∏ i ∈ U, (1+cost i))
  apply conditional.trans
  change M*P*Real.exp (-γ*μ) ≤ _
  by_cases pos : ∀ i ∈ U, 0 < (L i).card
  · have M0 : 0 ≤ M := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    have μ0 : 0 ≤ μ := sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold avoidCoupon; positivity))
    have mean : B-(∑ i ∈ U, loss i) ≤ Real.exp t*μ := chargeMeanBound R R0 R1 survive U L ht pos
    have expo : -γ*μ ≤ -k*B+∑ i ∈ U, k*loss i := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left mean hk, mul_le_mul_of_nonneg_right hγ μ0]
    have per (i : I) (hi : i ∈ U) : Real.exp (k*loss i) ≤ 1+cost i := by
      have hp : 0 < ((L i).card : ℝ) := Nat.cast_pos.mpr (pos i hi)
      have h := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le (fit _ (pos i hi)))
      dsimp only [cost,loss]
      rw [mul_div_assoc] at h
      linarith only [h, show (c+e*w (L i).card)/((L i).card:ℝ) =
        1/((L i).card:ℝ)*(c+e*w (L i).card) by ring]
    have pieces := prod_le_prod₀ (s := U) (fun i _ => (Real.exp_pos (k*loss i)).le) per
    have ex := Real.exp_le_exp.mpr expo
    rw [Real.exp_add,Real.exp_sum] at ex
    have whole := ex.trans (mul_le_mul_of_nonneg_left pieces (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left whole (mul_nonneg M0 hP)).trans_eq (by ring)
  · push Not at pos
    obtain ⟨i,hi,hn⟩ := pos
    have emp : M=0 := prod_eq_zero hi (by simp [show (L i).card = 0 by omega])
    simp [emp]

end TriangleFreeTransition.PositiveMark
