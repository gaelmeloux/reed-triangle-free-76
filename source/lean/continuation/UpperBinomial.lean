import UpperBinomialRows
import UpperSmoothing

namespace TriangleFreeTransition.UpperBinomial
open Finset

variable {I : Type*} [DecidableEq I] {q : ℕ}

private theorem padZero (p : List ℝ) (n : ℕ) (φ : ℕ → ℝ) (k : ℕ) :
    bernoulli (List.replicate n 0 ++ p) φ k = bernoulli p φ k := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bernoulli, ih]

/-- Convex binomial comparison for arbitrary independent neighbour lists.
Extra zero coordinates allow a common comparison palette in adjacent caps. -/
theorem starConvexPadded (U : Finset I) (L : I → Finset (Fin q))
    (φ : ℕ → ℝ) (hφ : Monotone (fun n => φ (n+1)-φ n)) (Q : ℕ) (hqQ : q ≤ Q) (hQ : 0 < Q) :
    (∑ g ∈ starChoices U L, φ (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) *
        ∑ j ∈ range (Q+1), (Q.choose j : ℝ) *
          ((∑ c, ∏ i ∈ U, avoidCoupon (L i) c)/Q)^j *
          (1-(∑ c, ∏ i ∈ U, avoidCoupon (L i) c)/Q)^(Q-j) * φ j := by
  classical
  let f (c : Fin q) := ∏ i ∈ U, avoidCoupon (L i) c
  let A := ∑ c, f c
  let raw := (List.finRange q).map f
  let p := List.replicate (Q-q) (0 : ℝ) ++ raw
  have rawlen : raw.length = q := by simp [raw]
  have len : p.length = Q := by simp [p, rawlen, Nat.sub_add_cancel hqQ]
  have rawsum : raw.sum = A := by
    simpa only [List.toFinset_finRange] using (List.sum_toFinset f (List.nodup_finRange q)).symm
  have psum : p.sum = A := by simp [p, rawsum]
  have rangef (c : Fin q) : 0 ≤ f c ∧ f c ≤ 1 := by
    have nn (i : I) : 0 ≤ avoidCoupon (L i) c := by unfold avoidCoupon; positivity
    have one (i : I) : avoidCoupon (L i) c ≤ 1 := by
      unfold avoidCoupon
      exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)
    exact ⟨prod_nonneg (fun i _ => nn i), by
      simpa [f] using (prod_le_prod₀ (s := U) (fun i _ => nn i) (fun i _ => one i))⟩
  have rangep (a : ℝ) (ha : a ∈ p) : 0 ≤ a ∧ a ≤ 1 := by
    change a ∈ List.replicate (Q-q) 0 ++ (List.finRange q).map f at ha
    rcases List.mem_append.mp ha with hz | hr
    · have : a = 0 := (List.mem_replicate.mp hz).2
      simp [this]
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
      exact rangef c
  have A0 : 0 ≤ A := sum_nonneg fun c _ => (rangef c).1
  have Acap : A ≤ Q := calc
    A ≤ ∑ _ : Fin q, (1 : ℝ) := sum_le_sum fun c _ => (rangef c).2
    _ = q := by simp
    _ ≤ Q := by exact_mod_cast hqQ
  have Q0 : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have smooth := bernoulli_le_binomial p φ (A/Q) hφ
    (fun a ha => (rangep a ha).1) (fun a ha => (rangep a ha).2)
    (div_nonneg A0 Q0.le) (by rwa [div_le_one Q0])
    (by rw [len, psum]; field_simp)
  rw [len] at smooth
  change bernoulli (List.replicate (Q-q) 0 ++ raw) φ 0 ≤ _ at smooth
  rw [padZero] at smooth
  exact (starIndependent U L φ hφ).trans (mul_le_mul_of_nonneg_left smooth
    (prod_nonneg fun _ _ => Nat.cast_nonneg _))

/-- The unpadded comparison uses precisely the actual palette size. -/
theorem starConvex (U : Finset I) (L : I → Finset (Fin q)) (φ : ℕ → ℝ)
    (hφ : Monotone (fun n => φ (n+1)-φ n)) (hq : 0 < q) :
    (∑ g ∈ starChoices U L, φ (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) *
        ∑ j ∈ range (q+1), (q.choose j : ℝ) *
          ((∑ c, ∏ i ∈ U, avoidCoupon (L i) c)/q)^j *
          (1-(∑ c, ∏ i ∈ U, avoidCoupon (L i) c)/q)^(q-j) * φ j :=
  starConvexPadded U L φ hφ q le_rfl hq

end TriangleFreeTransition.UpperBinomial
