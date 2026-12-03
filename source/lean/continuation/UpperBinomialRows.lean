import UpperBinomialBase
import CouponTransform

namespace TriangleFreeTransition.UpperBinomial
open Finset

variable {C : Type*}

private noncomputable def test (l : List C) (p : C → ℝ) (φ : ℕ → ℝ) :=
  bernoulli (l.map p) φ

private lemma test_cons (x : C) (l : List C) (p : C → ℝ) (φ : ℕ → ℝ) (k : ℕ) :
    test (x :: l) p φ k = (1-p x)*test l p φ k + p x*test l p φ (k+1) := rfl

private lemma test_diff (l : List C) (p : C → ℝ) (φ : ℕ → ℝ) (k : ℕ) :
    test l p (fun n => φ (n+1)-φ n) k = test l p φ (k+1) - test l p φ k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [test_cons, ih]; ring

private lemma countMono (l : List C) (p : C → ℝ) (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∀ x, p x ≤ 1) (φ : ℕ → ℝ) (inc : Monotone φ) : Monotone (test l p φ) := by
  induction l with
  | nil => exact inc
  | cons x l ih =>
    intro a b hab
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hab) (sub_nonneg.mpr (h1 x)))
      (mul_le_mul_of_nonneg_left (ih (by omega : a+1 ≤ b+1)) (h0 x))

private lemma parameterMono (l : List C) (r p : C → ℝ) (h0 : ∀ x, 0 ≤ r x)
    (hrp : ∀ x, r x ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (φ : ℕ → ℝ) (inc : Monotone φ) (k : ℕ) : test l r φ k ≤ test l p φ k := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    have htail := countMono l p (fun i => (h0 _).trans (hrp i)) h1 φ inc
      (show k ≤ k+1 by omega)
    calc
      _ ≤ (1-r x)*test l p φ k + r x*test l p φ (k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr ((hrp x).trans (h1 x))))
          (mul_le_mul_of_nonneg_left (ih (k+1)) (h0 x))
      _ ≤ _ := by
        rw [test_cons]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hrp x)) (sub_nonneg.mpr htail)]

variable [DecidableEq C]

private lemma avoid_range (A : Finset C) (c : C) :
    0 ≤ avoidCoupon A c ∧ avoidCoupon A c ≤ 1 := by
  unfold avoidCoupon
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c A))
    (Nat.cast_nonneg _)⟩

/-- A single categorical row is dominated by thinning its coordinates independently. -/
private lemma oneRow (l : List C) (hl : l.Nodup) (A : Finset C) (p : C → ℝ)
    (p0 : ∀ c, 0 ≤ p c) (p1 : ∀ c, p c ≤ 1)
    (φ : ℕ → ℝ) (conv : Monotone (fun n => φ (n+1)-φ n)) (k : ℕ) :
    (∑ y ∈ A, test l (Function.update p y 0) φ k) ≤
      A.card * test l (fun c => p c * avoidCoupon A c) φ k := by
  classical
  by_cases he : A = ∅
  · simp [he]
  have hA : 0 < (A.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp he))
  let r (c : C) := p c * avoidCoupon A c
  have r0 (c : C) : 0 ≤ r c := mul_nonneg (p0 c) (avoid_range A c).1
  have rp (c : C) : r c ≤ p c := mul_le_of_le_one_right (p0 c) (avoid_range A c).2
  change _ ≤ _ * test l r φ k
  induction l generalizing k with
  | nil => simp [test, bernoulli]
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    have distinct (y : C) (hy : y ∈ l) : y ≠ x := fun e => hx (e ▸ hy)
    have stable : l.map (Function.update p x 0) = l.map p :=
      List.map_congr_left fun y hy => Function.update_of_ne (distinct y hy) ..
    have unchanged (k : ℕ) : test l (Function.update p x 0) φ k = test l p φ k := by
      unfold test
      rw [stable]
    have single (y : C) : test (x :: l) (Function.update p y 0) φ k =
        (1-p x)*test l (Function.update p y 0) φ k +
          p x*test l (Function.update p y 0) φ (k+1) -
          (if x = y then p x * (test l p φ (k+1) - test l p φ k) else 0) := by
      by_cases h : x = y
      · subst y; simp [test_cons, unchanged]; ring
      · simp [test_cons, h]
    have grad := parameterMono l r p r0 rp p1 (fun n => φ (n+1)-φ n) conv k
    rw [test_diff, test_diff] at grad
    have coeff : (A.card : ℝ) * (p x-r x) = if x ∈ A then p x else 0 := by
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, r, avoidCoupon, card_erase_of_mem hxA,
          Nat.cast_sub (Nat.cast_pos.mp hA : 1 ≤ A.card), Nat.cast_one]
        field_simp
        ring
      · simp [hxA, r, avoidCoupon, hA.ne']
    simp_rw [single]
    rw [sum_sub_distrib, sum_add_distrib, ←mul_sum, ←mul_sum, sum_ite_eq, test_cons]
    have main := add_le_add (mul_le_mul_of_nonneg_left (ih hn k) (sub_nonneg.mpr (p1 x)))
        (mul_le_mul_of_nonneg_left (ih hn (k+1)) (p0 x))
    by_cases hxA : x ∈ A
    · simp only [hxA, ite_true] at coeff ⊢
      have factor := mul_le_mul_of_nonneg_left grad (p0 x)
      rw [←coeff] at factor
      nlinarith only [main, factor, congrArg (fun z => z*(test l p φ (k+1)-test l p φ k)) coeff]
    · simp only [hxA, ite_false, sub_zero] at coeff ⊢
      have : p x = r x := by rcases mul_eq_zero.mp coeff with h | h <;> linarith
      rw [←this]
      linarith only [main]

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

private theorem parameterBound (l : List C) (hl : l.Nodup) (φ : ℕ → ℝ)
    (conv : Monotone (fun n => φ (n+1)-φ n)) (k : ℕ)
    (U : Finset I) (L : I → Finset C) (p : C → ℝ)
    (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1) :
    (∑ g ∈ U.pi L, test l (missedParam U g p) φ k) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) *
        test l (fun c => p c * ∏ i ∈ U, avoidCoupon (L i) c) φ k := by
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
      have nn := prod_nonneg (s := U) (fun j _ => (avoid_range (L j) c).1)
      have upper : (∏ j ∈ U, avoidCoupon (L j) c) ≤ 1 := by
        simpa using (prod_le_prod₀ (s := U) (fun j _ => (avoid_range (L j) c).1)
                                    (fun j _ => (avoid_range (L j) c).2))
      exact ⟨mul_nonneg (hp0 c) nn, (mul_le_of_le_one_right (hp0 c) upper).trans (hp1 c)⟩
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
      _ = ∑ y ∈ L i, ∑ g ∈ U.pi L, test l (missedParam U g (Function.update p y 0)) φ k := by
        apply sum_congr rfl
        intro y _
        rw [sum_image (fun _ _ _ _ h => Pi.cons_injective fresh h)]
        exact sum_congr rfl fun g _ => congrArg (fun z => test l z φ k) (paramCons U i fresh y g p)
      _ ≤ ∑ y ∈ L i, m * test l (Function.update r y 0) φ k := by
        apply sum_le_sum
        intro y _
        have low (c : C) : 0 ≤ Function.update p y 0 c := by
          by_cases h : c = y <;> simp [h,hp0]
        have high (c : C) : Function.update p y 0 c ≤ 1 := by
          by_cases h : c = y <;> simp [h,hp1]
        refine (ih _ low high).trans_eq ?_
        have eq : (fun c => Function.update p y 0 c * ∏ j ∈ U, avoidCoupon (L j) c) =
            Function.update r y 0 := by
          funext c; by_cases h : c = y <;> simp [r,h]
        rw [eq]
      _ = m * ∑ y ∈ L i, test l (Function.update r y 0) φ k := (mul_sum ..).symm
      _ ≤ m * ((L i).card * test l (fun c => r c * avoidCoupon (L i) c) φ k) :=
        mul_le_mul_of_nonneg_left (oneRow l hl (L i) r (fun c => (range c).1)
                                  (fun c => (range c).2) φ conv k)
          (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      _ = _ := by
        rw [prod_insert fresh, ←mul_assoc, mul_comm m]
        congr 1
        apply congrArg (fun z => test l z φ k)
        funext c
        dsimp [r]
        rw [prod_insert fresh]
        ring

private theorem indicatorTest (l : List C) (hl : l.Nodup) (S : Finset C)
    (φ : ℕ → ℝ) (k : ℕ) : test l (fun c => if c ∈ S then 1 else 0) φ k =
      φ (k + (l.toFinset.filter (· ∈ S)).card) := by
  classical
  induction l generalizing k with
  | nil => simp [test, bernoulli]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have hnew : x ∉ l.toFinset.filter (· ∈ S) := fun h => hx (List.mem_toFinset.mp (mem_filter.mp h).1)
    by_cases h : x ∈ S
    · simp [test_cons, List.toFinset_cons, filter_insert, h, hnew, ih hn, Nat.add_right_comm, Nat.add_assoc]
    · simp [test_cons, List.toFinset_cons, filter_insert, h, ih hn]

/-- The missing-colour count of actual list draws is convex dominated by a sum
of independent Bernoulli variables with exactly its coordinate miss probabilities. -/
theorem starIndependent {q : ℕ} (U : Finset I) (L : I → Finset (Fin q))
    (φ : ℕ → ℝ) (conv : Monotone (fun n => φ (n+1)-φ n)) :
    (∑ g ∈ starChoices U L, φ (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) *
        bernoulli ((List.finRange q).map (fun c => ∏ i ∈ U, avoidCoupon (L i) c)) φ 0 := by
  classical
  let l := List.finRange q
  let missing (g : U → Fin q) := univ \ univ.image g
  have bound := parameterBound l (List.nodup_finRange q) φ conv 0 U L (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at bound
  refine Eq.trans_le ?_ bound
  refine sum_bij' (fun (g : U → Fin q) _ i hi => g ⟨i,hi⟩)
    (fun (h : ∀ i ∈ U, Fin q) _ (i : U) => h i i.property) ?_ ?_ (by intros; rfl) (by intros; rfl) ?_
  · intro g hg
    exact mem_pi.mpr fun i hi => Fintype.mem_piFinset.mp hg ⟨i,hi⟩
  · intro h hh
    exact Fintype.mem_piFinset.mpr fun i => mem_pi.mp hh i i.property
  · intro g _
    have eq : missedParam U (fun i hi => g ⟨i,hi⟩) (fun _ => 1) =
        fun c => if c ∈ missing g then 1 else 0 := by
      funext c; simp [missing,missedParam,Subtype.exists]
    rw [eq, indicatorTest l (List.nodup_finRange q)]
    change φ (missing g).card = _
    simp only [l, List.toFinset_finRange, Nat.zero_add, filter_mem_eq_inter, univ_inter]

end TriangleFreeTransition.UpperBinomial
