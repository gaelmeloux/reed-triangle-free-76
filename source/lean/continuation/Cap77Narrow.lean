import Cap77MarkedMiss

namespace TriangleFreeTransition.Cap77Narrow
open Finset Cap77MarkedMiss

variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

/-- Number of nominated two-element rows using the marked colour. -/
def incidence (B : Finset I) (L : I → Finset C) (c : C) : ℕ :=
  (B.filter fun i => c ∈ L i).card

omit [DecidableEq I] in
theorem incidenceSum (B : Finset I) (L : I → Finset C) (binary : ∀ i ∈ B, (L i).card = 2) :
    ∑ c : C, incidence B L c = 2 * B.card := by
  classical
  simp only [incidence, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ B, (L i).card := by
      apply sum_congr rfl
      intro i _
      simp
    _ = ∑ _i ∈ B, 2 := sum_congr rfl binary
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype C] [DecidableEq I] in
/-- Erasing c turns its incident binary rows into at most one forced peer each. -/
theorem forcedPeerCount (B : Finset I) (L : I → Finset C)
    (binary : ∀ i ∈ B, (L i).card = 2) (c : C) :
    ((B.filter fun i => c ∈ L i).biUnion fun i => (L i).erase c).card ≤ incidence B L c := by
  classical
  calc
    _ ≤ ∑ i ∈ B.filter (fun i => c ∈ L i), ((L i).erase c).card := card_biUnion_le
    _ = ∑ _i ∈ B.filter (fun i => c ∈ L i), 1 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ib,ic⟩ := mem_filter.mp hi
      have e := card_erase_add_one ic
      have w := binary i ib
      omega
    _ = _ := by simp [incidence]

omit [Fintype C] in
/-- Every binary row containing c loses precisely one of its two choices.
For other rows, including empty rows, erasure only lowers the count. -/
theorem binaryErasure (W B : Finset I) (sub : B ⊆ W) (L : I → Finset C)
    (binary : ∀ i ∈ B, (L i).card = 2) (c : C) :
    (∏ i ∈ W, (((L i).erase c).card : ℝ)) ≤
      (∏ i ∈ W, ((L i).card : ℝ)) * (1/2 : ℝ) ^ incidence B L c := by
  classical
  let D := B.filter fun i => c ∈ L i
  have ds : D ⊆ W := fun i hi => sub (mem_filter.mp hi).1
  have eq : (∏ i ∈ W, (if i ∈ D then (1/2 : ℝ) else 1)) = (1/2 : ℝ)^D.card := by
    rw [← prod_filter]
    simp [filter_mem_eq_inter, inter_eq_right.mpr ds]
  change _ ≤ (∏ i ∈ W, ((L i).card : ℝ)) * (1/2 : ℝ)^D.card
  rw [← eq, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  by_cases hi : i ∈ D
  · obtain ⟨inB, mem⟩ := mem_filter.mp hi
    have h1 := card_erase_add_one mem
    have h2 := binary i inB
    have hs : ((L i).erase c).card = 1 := by omega
    simp [hi,hs,h2]
  · simp only [hi, ite_false, mul_one, Nat.cast_le]
    exact card_le_card (erase_subset ..)

/-- Affine payment for the conditional comparison. A fibre below the original
mean cutoff `a` pays each marked mass at `alpha`, and each binary incidence
at `delta`. Both endpoints of every binary row are counted. -/
theorem markedIncidencePrice (W B : Finset I) (sub : B ⊆ W) (L : I → Finset (Fin 40))
    (binary : ∀ i ∈ B, (L i).card = 2)
    (K : Fin 40 → Finset (Fin 39)) (p : Fin 40 → ℝ)
    (hp : ∀ c, 0 ≤ p c ∧ p c ≤ 1)
    (mean : ∀ c, ((K c).card : ℝ) * p c ≤
      ∑ j ∈ K c, ∏ i ∈ W, avoidCoupon (remainingRow c (L i)) j)
    (a alpha delta : ℝ) (ha : 0 ≤ alpha)
    (mass : (∑ c : Fin 40, ∏ i ∈ W, (((L i).erase c).card : ℝ)) ≤
      (∏ i ∈ W, ((L i).card : ℝ))*a)
    (excess : ∀ c, (1/2 : ℝ) ^ incidence B L c *
      max (Cap79Prefix.binomial (K c).card (p c) (share UpperCount.w) - alpha) 0 ≤
        (incidence B L c : ℝ) * delta) :
    (∑ g ∈ starChoices W L, UpperCount.w (missCount g)) ≤
      (∏ i ∈ W, ((L i).card : ℝ)) * (a*alpha+(2*B.card)*delta) := by
  classical
  let M := ∏ i ∈ W, ((L i).card : ℝ)
  let E := fun c : Fin 40 => ∏ i ∈ W, (((L i).erase c).card : ℝ)
  let F := fun c : Fin 40 => Cap79Prefix.binomial (K c).card (p c) (share UpperCount.w)
  have hm : 0 ≤ M := prod_nonneg fun i _ => Nat.cast_nonneg _
  have he (c) : 0 ≤ E c := prod_nonneg fun i _ => Nat.cast_nonneg _
  have bound (c) : E c * F c ≤ E c * alpha + M * ((incidence B L c : ℝ) * delta) := by
    have row := binaryErasure W B sub L binary c
    change E c ≤ M * (1/2 : ℝ)^incidence B L c at row
    calc
      _ = E c * alpha + E c * (F c-alpha) := by ring
      _ ≤ E c * alpha + E c * max (F c-alpha) 0 := by gcongr; exact le_max_left ..
      _ ≤ E c * alpha + (M*(1/2 : ℝ)^incidence B L c)*max (F c-alpha) 0 := by
        gcongr
      _ ≤ _ := by rw [mul_assoc]; exact add_le_add_right (mul_le_mul_of_nonneg_left (excess c) hm) _
  have tot : (∑ c : Fin 40, (incidence B L c : ℝ)) = 2*(B.card : ℝ) := by
    exact_mod_cast incidenceSum B L binary
  calc
    _ ≤ ∑ c, E c * F c := markedBinomial W L _ (by rfl) inheritedShape.1 inheritedShape.2 K p hp mean
    _ ≤ _ := sum_le_sum fun c _ => bound c
    _ = (∑ c, E c) * alpha + M*((2*(B.card : ℝ))*delta) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul, tot]
    _ ≤ (M*a)*alpha+M*((2*(B.card : ℝ))*delta) :=
      add_le_add_left (mul_le_mul_of_nonneg_right mass ha) _
    _ = _ := by change _ = M*_; ring

/-- One binary row contributes two incidences; both erase masses are one. -/
theorem twoEndpoints :
    let L := fun _ : Fin 1 => (univ : Finset (Fin 2))
    (∑ c : Fin 2, incidence univ L c) = 2 ∧
    (∑ c : Fin 2, (((L 0).erase c).card : ℕ)) > 1 := by decide

end TriangleFreeTransition.Cap77Narrow
