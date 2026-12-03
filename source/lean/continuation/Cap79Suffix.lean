import Mathlib

namespace TriangleFreeTransition.Cap79Suffix
open Finset

variable {C : Type*} [DecidableEq C]

/-- One draw that hits a missing colour with probability `min s k / s`. -/
noncomputable def step (s : ℕ) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  let p := ((min s k : ℕ):ℝ) / s
  (1-p)*F k+p*F (k-1)

private theorem rangeProb (s k : ℕ) : 0 ≤ ((min s k:ℕ):ℝ)/s ∧ ((min s k:ℕ):ℝ)/s ≤ 1 := by
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast min_le_left s k) (Nat.cast_nonneg _)⟩

/-- A decreasing terminal reward stays decreasing after each comparison step. -/
theorem stepAntitone (s : ℕ) {F : ℕ → ℝ} (hF : Antitone F) : Antitone (step s F) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold step
  dsimp only
  simp only [Nat.add_one_sub_one]
  have p := rangeProb s k
  have next := rangeProb s (k+1)
  linarith only [mul_nonneg (sub_nonneg.mpr next.2) (sub_nonneg.mpr (hF (Nat.le_succ k))),
    mul_nonneg p.1 (sub_nonneg.mpr (hF (Nat.sub_le k 1)))]

/-- On any one row the exact hit count is the intersection with the missing set. -/
theorem rowIdentity (L K : Finset C) (F : ℕ → ℝ) :
    ∑ y ∈ L, F ((K.erase y).card) =
      ((L.card:ℝ)-(L ∩ K).card)*F K.card + ((L ∩ K).card:ℝ)*F (K.card-1) := by
  have eval (y : C) : F ((K.erase y).card) = F K.card +
      (if y ∈ K then F (K.card-1)-F K.card else 0) := by
    by_cases h : y ∈ K
    · simp [h,card_erase_of_mem h]
    · simp [h]
  simp_rw [eval]
  simp [sum_add_distrib,nsmul_eq_mul]
  ring

/-- A row with at least `s` available colours hits at most `min(1,k/s)` of the time,
including when some of its colours are outside the tracked set. -/
theorem rowBound (s : ℕ) (hs : 0 < s) (L K : Finset C) (hL : s ≤ L.card)
    {F : ℕ → ℝ} (hF : Antitone F) :
    (∑ y ∈ L, F ((K.erase y).card)) / L.card ≤ step s F K.card := by
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have l0 : (0:ℝ) < L.card := by exact_mod_cast hs.trans_le hL
  have prob : ((L ∩ K).card:ℝ)/L.card ≤ ((min s K.card:ℕ):ℝ)/s := by
    rcases le_total s K.card with h | h
    · rw [min_eq_left h,div_self s0.ne']
      exact (div_le_one₀ l0).mpr (by exact_mod_cast card_le_card inter_subset_left)
    · rw [min_eq_right h]
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card inter_subset_right) s0 (by exact_mod_cast hL)
  rw [rowIdentity]
  unfold step
  dsimp only
  have inc := mul_le_mul_of_nonneg_right prob (sub_nonneg.mpr (hF (Nat.sub_le K.card 1)))
  have eq : (((L.card:ℝ)-(L ∩ K).card)*F K.card + ((L ∩ K).card:ℝ)*F (K.card-1)) / L.card =
      F K.card + ((L ∩ K).card:ℝ)/L.card*(F (K.card-1)-F K.card) := by field_simp; ring
  rw [eq]
  linarith only [inc]

/-- Averaging over successive independent uniform rows. -/
noncomputable def suffixMean : List (Finset C) → Finset C → (ℕ → ℝ) → ℝ
  | [], K, F => F K.card
  | L :: R, K, F => (∑ y ∈ L, suffixMean R (K.erase y) F) / L.card

private theorem iterAnti (s h : ℕ) {F : ℕ → ℝ} (anti : Antitone F) :
    Antitone ((step s)^[h] F) := by
  induction h with
  | zero => exact anti
  | succ h ih => rw [Function.iterate_succ_apply']; exact stepAntitone s ih

/-- Any number of deferred rows, with arbitrary overlaps and a common lower size bound. -/
theorem suffixBound (s : ℕ) (hs : 0 < s) (R : List (Finset C)) (K : Finset C)
    (rows : ∀ L ∈ R, s ≤ L.card) {F : ℕ → ℝ} (anti : Antitone F) :
    suffixMean R K F ≤ ((step s)^[R.length] F) K.card := by
  induction R generalizing K with
  | nil => exact le_rfl
  | cons L R ih =>
    have low : s ≤ L.card := rows L (by simp)
    have tail (T) (hT : T ∈ R) := rows T (by simp [hT])
    rw [List.length_cons,Function.iterate_succ_apply']
    unfold suffixMean
    calc _ ≤ (∑ y ∈ L, ((step s)^[R.length] F) ((K.erase y).card)) / L.card :=
            div_le_div_of_nonneg_right (sum_le_sum (fun y _ => ih (K.erase y) tail)) (Nat.cast_nonneg _)
         _ ≤ _ := rowBound s hs L K low (iterAnti s R.length anti)

/-- The raw singleton reward violates the upper bound when the row misses its only tracked colour. -/
theorem nonmonotoneControl (F : ℕ → ℝ) (h0 : F 0 = 0) (h1 : F 1 = 1) :
    suffixMean ([{false}] : List (Finset Bool)) {true} F = 1 ∧ step 1 F 1 = 0 := by
  norm_num [suffixMean,step,h0,h1]

end TriangleFreeTransition.Cap79Suffix
