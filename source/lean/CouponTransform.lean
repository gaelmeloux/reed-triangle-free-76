import MarkedChoices

namespace TriangleFreeTransition
open Finset

private lemma firstOrderProduct {C : Type*} [DecidableEq C] (s : Finset C) (a b : C → ℝ)
    (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, 0 ≤ b c) :
    (∏ c ∈ s, a c) + (∑ c ∈ s, b c * ∏ j ∈ s.erase c, a j) ≤ ∏ c ∈ s, (a c + b c) := by
  classical
  let subsets := insert (∅ : Finset C) (s.image (fun c => ({c} : Finset C)))
  let val (t : Finset C) := (∏ c ∈ t, b c) * ∏ c ∈ s \ t, a c
  have incl : subsets ⊆ s.powerset := by
    intro t ht
    rcases mem_insert.mp ht with e | im
    · subst t; simp
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp im
      simpa using hc
  have enough := sum_le_sum_of_subset_of_nonneg (f := val) incl
    (fun t _ _ => mul_nonneg (prod_nonneg (fun i _ => hb i)) (prod_nonneg (fun i _ => ha i)))
  have fresh : (∅ : Finset C) ∉ s.image (fun c => ({c} : Finset C)) := by simp
  have inj : ∀ i ∈ s, ∀ j ∈ s, ({i} : Finset C) = {j} → i = j := fun _ _ _ _ h => by simpa using h
  calc
    _ = ∑ t ∈ subsets, val t := by
      rw [show subsets = _ from rfl,sum_insert fresh,sum_image inj]
      simp [val,sdiff_singleton_eq_erase]
    _ ≤ ∑ t ∈ s.powerset, val t := enough
    _ = _ := by simpa only [add_comm, val] using (prod_add b a s).symm

variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

/-- Probability that a uniform list draw avoids c, with value zero for an empty list. -/
noncomputable def avoidCoupon (A : Finset C) (c : C) : ℝ := ((A.erase c).card : ℝ) / A.card

omit [Fintype C] in
private lemma avoid_range (A : Finset C) (c : C) :
    0 ≤ avoidCoupon A c ∧ avoidCoupon A c ≤ 1 := by
  unfold avoidCoupon
  constructor
  · positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c A)) (Nat.cast_nonneg _)

private lemma oneDraw (A : Finset C) (r : C → ℝ) (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∀ c, r c ≤ 1) :
    (∑ y ∈ A, ∏ c, Function.update r y 1 c) ≤
      A.card * ∏ c, (1 - (1-r c) * avoidCoupon A c) := by
  classical
  by_cases empty : A = ∅
  · simp [empty]
  have npos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp empty))
  let b (c : C) := if c ∈ A then (1-r c) / A.card else 0
  let rest (c : C) := ∏ j ∈ univ.erase c, r j
  have bj (c : C) : 0 ≤ b c := by
    dsimp [b]; split <;> positivity [sub_nonneg.mpr (hr1 c)]
  have eq (y : C) : (∏ c, Function.update r y 1 c) =
      (∏ c, r c) + (1-r y)*rest y := by
    rw [prod_update_of_mem (mem_univ y),one_mul,sdiff_singleton_eq_erase,
      ← mul_prod_erase univ r (mem_univ y)]
    dsimp [rest]; ring
  have terms : (∑ c ∈ A, (1-r c)*rest c) = A.card * ∑ c, b c * rest c := by
    rw [← sum_subset (s₁ := A) (s₂ := univ) (subset_univ A)
      (f := fun c => b c * rest c) (fun c _ h => by simp [b,h]),mul_sum]
    apply sum_congr rfl
    intro c hc
    simp [b,hc]
    field_simp
  have simplifyFactor (c : C) : r c + b c = 1 - (1-r c) * avoidCoupon A c := by
    by_cases hc : c ∈ A
    · simp only [b,hc,↓reduceIte,avoidCoupon,card_erase_of_mem hc,
        Nat.cast_sub (Nat.cast_pos.mp npos : 1 ≤ A.card),
        Nat.cast_one]
      field_simp
      ring
    · simp [b, hc, avoidCoupon,npos.ne']
  calc
    _ = A.card * ((∏ c, r c) + ∑ c, b c * rest c) := by
      simp_rw [eq]; rw [sum_add_distrib,terms]
      simp [mul_add]
    _ ≤ A.card * ∏ c, (r c+b c) := mul_le_mul_of_nonneg_left (firstOrderProduct univ r b hr0 bj) npos.le
    _ = _ := by simp_rw [simplifyFactor]

private noncomputable def weight (U : Finset I) (g : ∀ i ∈ U, C) (x : C → ℝ) : ℝ := by
  classical exact ∏ c, if (∀ i, ∀ h : i ∈ U, g i h ≠ c) then x c else 1

private lemma weightCons (U : Finset I) (i : I) (fresh : i ∉ U) (y : C)
    (g : ∀ j ∈ U,C) (x : C → ℝ) :
    weight (insert i U) (Pi.cons U i y g) x = weight U g (Function.update x y 1) := by
  classical
  unfold weight
  apply prod_congr rfl
  intro c _
  have eq : (∀ a, ∀ h : a ∈ insert i U, Pi.cons U i y g a h ≠ c) ↔
      y ≠ c ∧ (∀ a, ∀ h : a ∈ U, g a h ≠ c) := by
    constructor
    · intro hn
      refine ⟨by simpa using hn i (mem_insert_self ..), ?_⟩
      intro a ha
      have ia : i ≠ a := fun h => fresh (h ▸ ha)
      simpa only [Pi.cons_ne ia] using hn a (mem_insert_of_mem ha)
    · rintro ⟨hy,hg⟩ a ha
      by_cases e : i = a
      · subst a; simpa using hy
      · rw [Pi.cons_ne e]
        apply hg
  simp only [eq]
  by_cases hh : ∀ a, ∀ h : a ∈ U, g a h ≠ c
  · by_cases yc : y = c
    · simp [hh,yc]
    · simp [hh,yc,Ne.symm yc]
  · simp [hh]

private lemma weightPiBound (U : Finset I) (L : I → Finset C) (x : C → ℝ)
    (hx0 : ∀ c, 0 ≤ x c) (hx1 : ∀ c, x c ≤ 1) :
    (∑ g ∈ U.pi L, weight U g x) ≤ (∏ i ∈ U, ((L i).card : ℝ)) *
        ∏ c, (1-(1-x c) * ∏ i ∈ U, avoidCoupon (L i) c) := by
  classical
  induction U using Finset.induction generalizing x with
  | empty => simp [weight]
  | insert i U fresh ih =>
    let m := ∏ j ∈ U, ((L j).card : ℝ)
    let avoid (c : C) := ∏ j ∈ U, avoidCoupon (L j) c
    let r (c : C) := 1-(1-x c)*avoid c
    have range (c : C) : 0 ≤ avoid c ∧ avoid c ≤ 1 :=
      ⟨prod_nonneg (fun j _ => (avoid_range (L j) c).1),
       by simpa using (prod_le_prod₀ (s := U) (fun j _ => (avoid_range (L j) c).1) (fun j _ => (avoid_range (L j) c).2))⟩
    have r0 (c : C) : 0 ≤ r c := by
      have h := mul_le_mul_of_nonneg_right (show 1-x c ≤ 1 by linarith [hx0 c]) (range c).1
      have h1 := (range c).2
      dsimp [r]; linarith
    have r1 (c : C) : r c ≤ 1 := by
      dsimp [r]; linarith [mul_nonneg (sub_nonneg.mpr (hx1 c)) (range c).1]
    have disj : ∀ y ∈ L i, ∀ z ∈ L i, y ≠ z →
        Disjoint (image (Pi.cons U i y) (U.pi L)) (image (Pi.cons U i z) (U.pi L)) := by
      intro y _ z _ hyz
      apply disjoint_left.mpr
      rintro f hf1 hf2
      obtain ⟨g,_,hg⟩ := mem_image.mp hf1
      obtain ⟨h,_,hh⟩ := mem_image.mp hf2
      exact hyz (by simpa using congrArg (fun F => F i (mem_insert_self i U)) (hg.trans hh.symm))
    rw [pi_insert fresh,sum_biUnion disj]
    calc
      _ = ∑ y ∈ L i, ∑ g ∈ U.pi L, weight U g (Function.update x y 1) := by
        apply sum_congr rfl
        intro y _
        rw [sum_image (fun _ _ _ _ h => Pi.cons_injective fresh h)]
        exact sum_congr rfl fun g _ => weightCons U i fresh y g x
      _ ≤ ∑ y ∈ L i, m * ∏ c, Function.update r y 1 c := by
        apply sum_le_sum
        intro y _
        have low (c : C) : 0 ≤ Function.update x y 1 c := by
          by_cases h : c = y <;> simp [h, hx0]
        have high (c : C) : Function.update x y 1 c ≤ 1 := by
          by_cases h : c = y <;> simp [h, hx1]
        refine (ih _ low high).trans_eq ?_
        congr 1
        apply prod_congr rfl
        intro c _
        by_cases h : c = y <;> simp [h, r, avoid]
      _ = m * (∑ y ∈ L i, ∏ c, Function.update r y 1 c) := (mul_sum ..).symm
      _ ≤ m * ((L i).card * ∏ c, (1-(1-r c)*avoidCoupon (L i) c)) :=
        mul_le_mul_of_nonneg_left (oneDraw (L i) r r0 r1) (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      _ = _ := by
        rw [prod_insert fresh]
        rw [← mul_assoc,mul_comm m]
        congr 1
        apply prod_congr rfl
        intro c _
        rw [prod_insert fresh]
        unfold r avoid
        ring

/-- Conditional on arbitrary neighbour lists, the product of weights on the colours
missed by all draws has expectation at most the product of its marginal expectations.
The unnormalised statement includes exteriors with an empty neighbour list. -/
theorem couponTransform (U : Finset I) (L : I → Finset C) (x : C → ℝ)
    (hx0 : ∀ c, 0 ≤ x c) (hx1 : ∀ c, x c ≤ 1) :
    (∑ g ∈ starChoices U L, ∏ c ∈ (univ \ univ.image g), x c) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) * ∏ c, (1-(1-x c) * ∏ i ∈ U, avoidCoupon (L i) c) := by
  classical
  apply le_trans _ (weightPiBound U L x hx0 hx1)
  apply le_of_eq
  refine sum_bij' (fun (g : U → C) _ i hi => g ⟨i,hi⟩)
    (fun (h : ∀ i ∈ U, C) _ (i : U) => h i i.property) ?_ ?_ (by intros; rfl) (by intros; rfl) ?_
  · intro g hg
    exact mem_pi.mpr fun i hi => Fintype.mem_piFinset.mp hg ⟨i,hi⟩
  · intro h hh
    exact Fintype.mem_piFinset.mpr fun i => mem_pi.mp hh i i.property
  · intro g _
    have same : (univ \ univ.image g) = univ.filter (fun c => ∀ i, ∀ h : i ∈ U, g ⟨i,h⟩ ≠ c) := by
      ext c
      simp [Subtype.exists]
    rw [same,prod_filter]
    rfl

/-- Exponential moment of the number of missing colours for a fixed exterior. -/
theorem couponLaplace (U : Finset I) (L : I → Finset C) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑ g ∈ starChoices U L, x ^ missCount g) ≤ (∏ i ∈ U, ((L i).card : ℝ)) *
        Real.exp (-(1-x) * ∑ c, ∏ i ∈ U, avoidCoupon (L i) c) := by
  classical
  have first := couponTransform U L (fun _ => x) (fun _ => hx0) (fun _ => hx1)
  simp only [prod_const] at first
  apply first.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro c _
    have h : (∏ j ∈ U, avoidCoupon (L j) c) ≤ 1 := by
      simpa using (prod_le_prod₀ (s := U) (fun j _ => (avoid_range (L j) c).1)
        (fun j _ => (avoid_range (L j) c).2))
    have pos := prod_nonneg (s := U) (fun j _ => (avoid_range (L j) c).1)
    linarith [mul_le_mul_of_nonneg_right (show 1-x ≤ 1 by linarith) pos]
  · intro c _
    linarith [Real.add_one_le_exp (-(1-x) * ∏ i ∈ U, avoidCoupon (L i) c)]

end TriangleFreeTransition
