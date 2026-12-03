import CouponTransform

namespace TriangleFreeTransition.PositiveCoupon
open Finset

private noncomputable def linearTerm {C : Type*} [DecidableEq C]
    (s : Finset C) (a x : C → ℝ) :=
  ∑ j ∈ s, x j * ∏ c ∈ s.erase j, a c

private noncomputable def remainder {C : Type*} [DecidableEq C]
    (s : Finset C) (a x : C → ℝ) :=
  (∏ c ∈ s, (a c+x c)) - (∏ c ∈ s, a c) - linearTerm s a x

private lemma remStep {C : Type*} [DecidableEq C] (s : Finset C) (a x : C → ℝ)
    (i : C) (hi : i ∉ s) :
    remainder (insert i s) a x = (a i + x i) * remainder s a x + x i * linearTerm s a x := by
  have lin : linearTerm (insert i s) a x = x i * (∏ c ∈ s, a c) + a i * linearTerm s a x := by
    unfold linearTerm
    rw [sum_insert hi, erase_insert hi, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have ij : j ≠ i := ne_of_mem_of_not_mem hj hi
    rw [erase_insert_of_ne ij.symm, prod_insert (fun h => hi (mem_of_mem_erase h))]
    ring
  unfold remainder
  rw [lin,prod_insert hi,prod_insert hi]
  ring

private lemma remNonneg {C : Type*} [DecidableEq C] (s : Finset C) (a x : C → ℝ)
    (ha : ∀ c, 0 ≤ a c) (hx : ∀ c, 0 ≤ x c) : 0 ≤ remainder s a x := by
  induction s using Finset.induction_on with
  | empty => simp [remainder,linearTerm]
  | @insert i s hi ih =>
    rw [remStep _ _ _ _ hi]
    apply add_nonneg (mul_nonneg (add_nonneg (ha _) (hx _)) ih)
    exact mul_nonneg (hx i) (sum_nonneg fun j _ => mul_nonneg (hx j) (prod_nonneg fun c _ => ha c))

/-- A coupled second-order product remainder; all terms after the first two
    carry two increments and can be compared without losing the atom at zero. -/
private theorem compareRem {C : Type*} [DecidableEq C] (s : Finset C)
    (a b x : C → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ c, 0 ≤ b c) (hx : ∀ c, 0 ≤ x c)
    (hba : ∀ c, b c ≤ a c) (hfull : ∀ c, b c+x c ≤ a c+t*x c) :
    t^2 * remainder s b x ≤ remainder s a (fun c => t*x c) := by
  induction s using Finset.induction_on with
  | empty => simp [remainder,linearTerm]
  | @insert i s hi ih =>
    rw [remStep _ _ _ _ hi,remStep _ _ _ _ hi]
    have lc : t * linearTerm s b x ≤ linearTerm s a (fun c => t*x c) := by
      unfold linearTerm
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun c _ => hb c) (fun c _ => hba c))
        (mul_nonneg ht (hx j))
    have first := mul_le_mul (hfull i) ih
      (mul_nonneg (sq_nonneg t) (remNonneg s b x hb hx))
      ((add_nonneg (hb i) (hx i)).trans (hfull i))
    have second := mul_le_mul_of_nonneg_left lc (mul_nonneg ht (hx i))
    change _ ≤ (a i+t*x i)*_ + (t*x i)*_ 
    nlinarith only [first,second]



variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def productDiff (t : ℝ) (p : C → ℝ) :=
  (∏ c, (1-t*p c)) - t^2 * ∏ c, (1-p c)

private theorem oneRow (A : Finset C) (p : C → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1) :
    (∑ y ∈ A, productDiff t (Function.update p y 0)) ≤
      A.card * productDiff t (fun c => p c * avoidCoupon A c) := by
  classical
  by_cases he : A = ∅
  · simp [he]
  have hA : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp he))
  let x (c : C) := if c ∈ A then p c / A.card else 0
  let a (c : C) := 1-t*p c
  let b (c : C) := 1-p c
  have hx (c : C) : 0 ≤ x c := by dsimp [x]; split <;> positivity [hp0 c]
  have hx' (c : C) : x c ≤ p c := by
    dsimp [x]
    split
    · exact div_le_self (hp0 c) (by exact_mod_cast (card_pos.mpr (ne_empty_iff_nonempty.mp he)))
    · exact hp0 c
  have keep (c : C) : p c * avoidCoupon A c = p c - x c := by
    by_cases hc : c ∈ A
    · simp only [avoidCoupon, card_erase_of_mem hc, x, hc, ite_true,
        Nat.cast_sub (Nat.cast_pos.mp hA : 1 ≤ A.card),Nat.cast_one]
      field_simp
    · simp [x,hc,avoidCoupon,hA.ne']
  have cmp := compareRem univ a b x t ht0 (fun c => sub_nonneg.mpr (hp1 c)) hx
    (fun c => by dsimp [a,b]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (hp0 c)])
    (fun c => by dsimp [a,b]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (hx' c))])
  have first {w : C → ℝ} (k : ℝ) :
      (∑ y ∈ A, (k*p y) * (∏ c ∈ univ.erase y, w c)) =
      A.card * linearTerm univ w (fun c => k*x c) := by
    unfold linearTerm
    rw [← sum_subset (s₁ := A) (s₂ := univ) (subset_univ A)
      (f := fun c => k*x c * ∏ j ∈ univ.erase c, w j) (fun c _ h => by simp [x,h]),mul_sum]
    refine sum_congr rfl fun y hy => ?_
    dsimp [x]; rw [ite_eq_left hy]; field_simp
  have single (y : C) (k : ℝ) :
      (∏ c, (1-k*(Function.update p y 0 c))) = (∏ c, (1-k*p c)) +
        (k*p y) * ∏ c ∈ univ.erase y, (1-k*p c) := by
    rw [←mul_prod_erase univ (fun c => 1-k*Function.update p y 0 c) (mem_univ y),
        ←mul_prod_erase univ (fun c => 1-k*p c) (mem_univ y)]
    have eq : (∏ c ∈ univ.erase y, (1-k*Function.update p y 0 c)) =
        ∏ c ∈ univ.erase y, (1-k*p c) :=
      prod_congr rfl fun c hc => by rw [Function.update_of_ne (mem_erase.mp hc).1]
    rw [eq,Function.update_self]
    ring
  have average (k : ℝ) :
      (∑ y ∈ A, ∏ c, (1-k*Function.update p y 0 c)) =
        A.card * ((∏ c, (1-k*p c)) + linearTerm univ (fun c => 1-k*p c) (fun c => k*x c)) := by
    simp_rw [single]
    rw [sum_add_distrib,first]
    simp [mul_add]
  have ea (c : C) : 1-t*(p c*avoidCoupon A c) = a c+t*x c := by rw [keep]; dsimp [a]; ring
  have eb (c : C) : 1-p c*avoidCoupon A c = b c+x c := by rw [keep]; dsimp [b]; ring
  unfold productDiff
  rw [sum_sub_distrib, ←mul_sum, average t]
  have av1 := average 1
  simp only [one_mul] at av1
  rw [av1]
  simp_rw [ea,eb]
  have alg (v w : ℝ) : (A.card : ℝ)*v - t^2*(A.card*w) = A.card*(v-t^2*w) := by ring
  rw [alg]
  apply mul_le_mul_of_nonneg_left _ hA.le
  dsimp [remainder] at cmp
  change (∏ c, a c) + linearTerm univ a (fun c => t*x c) -
    t^2*((∏ c, b c) + linearTerm univ b x) ≤ _
  linarith only [cmp]



variable {I : Type*} [DecidableEq I]

private noncomputable def missedParam (U : Finset I) (g : ∀ i ∈ U, C) (p : C → ℝ) (c : C) : ℝ := by
  classical exact if (∀ i, ∀ h : i ∈ U, g i h ≠ c) then p c else 0

private lemma paramCons (U : Finset I) (i : I) (fresh : i ∉ U) (y : C)
    (g : ∀ j ∈ U, C) (p : C → ℝ) :
    missedParam (insert i U) (Pi.cons U i y g) p = missedParam U g (Function.update p y 0) := by
  classical
  funext c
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
  simp only [missedParam,eq]
  by_cases same : c = y
  · subst c; simp
  · simp [same,Ne.symm same]

private theorem parameterBound (U : Finset I) (L : I → Finset C) (p : C → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1) :
    (∑ g ∈ U.pi L, productDiff t (missedParam U g p)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) * productDiff t (fun c => p c * ∏ i ∈ U, avoidCoupon (L i) c) := by
  classical
  induction U using Finset.induction generalizing p with
  | empty =>
    have emp : missedParam (∅ : Finset I) (Pi.empty fun _ => C) p = p := by
      funext c; simp [missedParam]
    simp [emp]
  | insert i U fresh ih =>
    let m := ∏ j ∈ U, ((L j).card : ℝ)
    let r (c : C) := p c * ∏ j ∈ U, avoidCoupon (L j) c
    have range (c : C) : 0 ≤ r c ∧ r c ≤ 1 := by
      have h0 (j) : 0 ≤ avoidCoupon (L j) c := by unfold avoidCoupon; positivity
      have h1 (j) : avoidCoupon (L j) c ≤ 1 := by
        unfold avoidCoupon
        exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L j))) (Nat.cast_nonneg _)
      have prod1 : (∏ j ∈ U, avoidCoupon (L j) c) ≤ 1 := by
        simpa using (prod_le_prod₀ (s := U) (fun j _ => h0 j) (fun j _ => h1 j))
      exact ⟨mul_nonneg (hp0 c) (prod_nonneg fun j _ => h0 j),
        by nlinarith only [mul_le_mul_of_nonneg_right (hp1 c) (prod_nonneg (s := U) fun j _ => h0 j),prod1]⟩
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
      _ = ∑ y ∈ L i, ∑ g ∈ U.pi L, productDiff t (missedParam U g (Function.update p y 0)) := by
        apply sum_congr rfl
        intro y _
        rw [sum_image (fun _ _ _ _ h => Pi.cons_injective fresh h)]
        exact sum_congr rfl fun g _ => congrArg (productDiff t) (paramCons U i fresh y g p)
      _ ≤ ∑ y ∈ L i, m * productDiff t (Function.update r y 0) := by
        apply sum_le_sum
        intro y _
        have low (c : C) : 0 ≤ Function.update p y 0 c := by
          by_cases h : c = y <;> simp [h,hp0]
        have high (c : C) : Function.update p y 0 c ≤ 1 := by
          by_cases h : c = y <;> simp [h,hp1]
        refine (ih _ low high).trans_eq ?_
        congr 2
        funext c
        by_cases eq : c = y <;> simp [eq,r]
      _ = m * ∑ y ∈ L i, productDiff t (Function.update r y 0) := (mul_sum ..).symm
      _ ≤ m * ((L i).card * productDiff t (fun c => r c * avoidCoupon (L i) c)) :=
        mul_le_mul_of_nonneg_left (oneRow (L i) r t ht0 ht1 (fun c => (range c).1)
          (fun c => (range c).2)) (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      _ = _ := by
        rw [prod_insert fresh,←mul_assoc,mul_comm m]
        congr 2
        funext c
        dsimp [r]
        rw [prod_insert fresh]
        ring



private lemma atomBound (M : Finset C) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (if M.card = 0 then 0 else z^(M.card-1)) ≤
      productDiff (1-z) (fun c => if c ∈ M then 1 else 0) / z := by
  classical
  have eval (k : ℝ) : (∏ c : C, (1-k*(if c ∈ M then 1 else 0))) = (1-k)^M.card := by
    rw [← prod_const (s := M) (b := 1-k), ← Fintype.prod_ite_mem M (fun _ => 1-k)]
    apply prod_congr rfl
    intro c _
    by_cases h : c ∈ M <;> simp [h]
  unfold productDiff
  rw [eval]
  have e := eval 1
  simp only [one_mul, sub_self] at e
  rw [e]
  simp only [sub_sub_cancel]
  cases h : M.card with
  | zero =>
    simp
    exact div_nonneg (by nlinarith only [mul_nonneg hz0.le (show 0 ≤ 2-z by linarith)]) hz0.le
  | succ n =>
    simp [pow_succ,hz0.ne']

/-- The true star choices obey the coupled product bound, with the positive-list
mark zero on an empty output. The unnormalised statement covers empty input lists. -/
theorem starPositiveMark (U : Finset I) (L : I → Finset C) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∑ g ∈ starChoices U L, if missCount g = 0 then 0 else z^(missCount g-1)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) *
        (productDiff (1-z) (fun c => ∏ i ∈ U, avoidCoupon (L i) c) / z) := by
  classical
  let missing (g : U → C) := univ \ univ.image g
  let p (g : U → C) (c : C) : ℝ := if c ∈ missing g then 1 else 0
  have reindex : (∑ g ∈ starChoices U L, productDiff (1-z) (p g)) =
      ∑ f ∈ U.pi L, productDiff (1-z) (missedParam U f (fun _ => 1)) := by
    refine sum_bij' (fun (g : U → C) _ i hi => g ⟨i,hi⟩)
      (fun (h : ∀ i ∈ U, C) _ (i : U) => h i i.property) ?_ ?_ (by intros; rfl) (by intros; rfl) ?_
    · intro g hg
      exact mem_pi.mpr fun i hi => Fintype.mem_piFinset.mp hg ⟨i,hi⟩
    · intro h hh
      exact Fintype.mem_piFinset.mpr fun i => mem_pi.mp hh i i.property
    · intro g _
      congr 1
      funext c
      simp [p,missing,missedParam,Subtype.exists]
  have bound := parameterBound U L (fun _ => 1) (1-z) (by linarith) (by linarith)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at bound
  calc
    _ ≤ ∑ g ∈ starChoices U L, productDiff (1-z) (p g) / z :=
      sum_le_sum fun g _ => atomBound (missing g) z hz0 hz1
    _ = (∑ f ∈ U.pi L, productDiff (1-z) (missedParam U f (fun _ => 1))) / z := by
      rw [← sum_div,reindex]
    _ ≤ _ := (div_le_div_of_nonneg_right bound hz0.le).trans_eq (by ring)

end TriangleFreeTransition.PositiveCoupon
