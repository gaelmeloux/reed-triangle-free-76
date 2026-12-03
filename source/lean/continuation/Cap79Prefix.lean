import UpperBinomial
import Cap79Suffix

namespace TriangleFreeTransition.Cap79Prefix
open Finset UpperBinomial

variable {C : Type*}

private theorem countAnti (l : List ℝ) (bounds : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1)
    (F : ℕ → ℝ) (anti : Antitone F) : Antitone (bernoulli l F) := by
  induction l with
  | nil => exact anti
  | cons a l ih =>
    have tail := ih (fun x hx => bounds x (by simp [hx]))
    intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (tail hij) (sub_nonneg.mpr (bounds a (by simp)).2))
      (mul_le_mul_of_nonneg_left (tail (Nat.succ_le_succ hij)) (bounds a (by simp)).1)

private theorem shrink (l : List C) (keep : C → Bool) (f : C → ℝ) (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1)
    (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) (F : ℕ → ℝ) (anti : Antitone F) (k : ℕ) :
    bernoulli (l.map f) F k ≤ bernoulli ((l.filter keep).map (fun c => θ*f c)) F k := by
  have range (c) : 0 ≤ θ*f c ∧ θ*f c ≤ 1 :=
    ⟨mul_nonneg hθ.1 (hf c).1,(mul_le_of_le_one_left (hf c).1 hθ.2).trans (hf c).2⟩
  induction l generalizing k with
  | nil => exact le_rfl
  | cons c l ih =>
    let tail := bernoulli ((l.filter keep).map (fun x => θ*f x)) F
    have hm : tail (k+1) ≤ tail k := countAnti _ (fun _ hx => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      exact range x) F anti (Nat.le_succ _)
    have both := add_le_add (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr (hf c).2))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (hf c).1)
    change _ ≤ (1-f c)*tail k+f c*tail (k+1) at both
    by_cases hc : keep c = true
    · simp only [List.filter_cons_of_pos hc,List.map_cons,UpperBinomial.bernoulli]
      change _ ≤ (1-θ*f c)*tail k+(θ*f c)*tail (k+1)
      exact both.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (hf c).1 hθ.2)) (sub_nonneg.mpr hm)])
    · simp only [List.filter_cons_of_neg hc,List.map_cons,UpperBinomial.bernoulli]
      exact both.trans (by nlinarith only [mul_nonneg (hf c).1 (sub_nonneg.mpr hm)])

/-- Binomial expectation on exactly the declared number of tracked labels. -/
noncomputable def binomial (n : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n+1), (n.choose j:ℝ)*p^j*(1-p)^(n-j)*F j

variable {I : Type*} [DecidableEq I] {q : ℕ}

/-- A lower bound on the mean over **any** chosen colour set gives a binomial
upper estimate for a decreasing convex test on the entire prefix miss count. -/
theorem prefixBound (W : Finset I) (L : I → Finset (Fin q)) (K : Finset (Fin q))
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (F : ℕ → ℝ) (anti : Antitone F)
    (conv : Monotone (fun k => F (k+1)-F k))
    (mean : (K.card:ℝ)*p ≤ ∑ c ∈ K, ∏ i ∈ W, avoidCoupon (L i) c) :
    (∑ h ∈ starChoices W L, F (missCount h)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*binomial K.card p F := by
  classical
  let f (c : Fin q) := ∏ i ∈ W, avoidCoupon (L i) c
  let a := ∑ c ∈ K, f c
  let θ : ℝ := (K.card:ℝ)*p/a
  let letters := (List.finRange q).filter (fun c => c ∈ K)
  have hr (c) : 0 ≤ f c ∧ f c ≤ 1 := by
    have coord (i : I) : 0 ≤ avoidCoupon (L i) c ∧ avoidCoupon (L i) c ≤ 1 := by
      unfold avoidCoupon
      exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)⟩
    exact ⟨prod_nonneg (fun i _ => (coord i).1),prod_le_one₀ (fun i _ => (coord i).1) (fun i _ => (coord i).2)⟩
  have a0 : 0 ≤ a := sum_nonneg (fun c _ => (hr c).1)
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1) a0,div_le_one_of_le₀ mean a0⟩
  have prod : θ*a = (K.card:ℝ)*p := by
    by_cases hz : a = 0
    · have v : (K.card:ℝ)*p = 0 := le_antisymm (le_trans mean hz.le) (mul_nonneg (Nat.cast_nonneg _) hp.1)
      simp [hz,v]
    · exact div_mul_cancel₀ _ hz
  have seteq : letters.toFinset = K := by ext c; simp [letters]
  have distinct : letters.Nodup := (List.nodup_finRange q).filter _
  have length : letters.length = K.card := by rw [←List.toFinset_card_of_nodup distinct,seteq]
  let vals := letters.map (fun c => θ*f c)
  have valrange (y : ℝ) (hy : y ∈ vals) : 0 ≤ y ∧ y ≤ 1 := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨mul_nonneg hθ.1 (hr c).1,(mul_le_of_le_one_left (hr c).1 hθ.2).trans (hr c).2⟩
  have len : vals.length = K.card := by simp [vals,length]
  have sumv : vals.sum = (vals.length:ℝ)*p := by
    rw [len,←prod]
    change (letters.map (fun c => θ*f c)).sum = θ*∑ c ∈ K, f c
    rw [←List.sum_toFinset _ distinct,seteq,mul_sum]
  have smooth := bernoulli_le_binomial vals F p conv (fun y hy => (valrange y hy).1)
    (fun y hy => (valrange y hy).2) hp.1 hp.2 sumv
  rw [len] at smooth
  have thin := shrink (List.finRange q) (fun c => c ∈ K) f hr θ hθ F anti 0
  exact (starIndependent W L F conv).trans (mul_le_mul_of_nonneg_left (thin.trans smooth)
    (prod_nonneg (fun i _ => Nat.cast_nonneg _)))

end TriangleFreeTransition.Cap79Prefix
