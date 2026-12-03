import Cap81TripleStar
import Cap79Singletons

namespace TriangleFreeTransition.Cap79ListRows
open Finset UpperCount PairStar TripleStar Cap79Singletons

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- Repeated forced colours leave at least as many tracked labels as distinct singleton rows would. -/
theorem trackedPalette (W : Finset I) (L : I → Finset (Fin 41)) :
    ∃ K : Finset (Fin 41), K.card = 41 - (singles W L).card ∧
      ∀ i ∈ singles W L, ∀ c ∈ K, c ∉ L i := by
  let S := singles W L
  have bd : (S.biUnion L).card ≤ S.card := by
    calc _ ≤ ∑ i ∈ S, (L i).card := card_biUnion_le
         _ = ∑ _i ∈ S, 1 := sum_congr rfl (fun _ hi => (mem_filter.mp hi).2)
         _ = _ := by simp
  have room : 41 - S.card ≤ (univ \ S.biUnion L).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨K,sub,size⟩ := exists_subset_card_eq room
  exact ⟨K,size,fun i hi c hc mem => (mem_sdiff.mp (sub hc)).2 (mem_biUnion.mpr ⟨i,hi,mem⟩)⟩

/-- The original and reduced number of rows, even if some forced colours coincide. -/
theorem nonsingleInfo (W : Finset I) (L : I → Finset (Fin 41))
    (pos : ∀ i ∈ W, 0 < (L i).card) :
    (singles W L).card + (W \ singles W L).card = W.card ∧
      ∀ i ∈ W \ singles W L, 2 ≤ (L i).card ∧ (L i).card ≤ 41 := by
  have sub : singles W L ⊆ W := filter_subset _ _
  constructor
  · rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  · intro i hi
    obtain ⟨iw,ns⟩ := mem_sdiff.mp hi
    have ne : (L i).card ≠ 1 := fun e => ns (mem_filter.mpr ⟨iw,e⟩)
    exact ⟨by have := pos i iw; omega,by simpa using (L i).card_le_univ⟩

omit [DecidableEq I] in
private theorem sumSub {A B : Finset I} (sub : A ⊆ B) (f : I → ℝ) (pos : ∀ i, 0 ≤ f i) :
    (∑ i ∈ A, f i) ≤ ∑ i ∈ B, f i :=
  sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)

/-- Twenty-four singleton rows alone pay for the full unit weight. No range of
    the numerical grid or distinctness of singleton colours is needed here. -/
theorem manySingles (W : Finset I) (s : I → ℕ) (many : 24 ≤ (W.filter (fun i => s i = 1)).card) :
    1 ≤ 0.0709+0.001102*pairs W w s+0.0000325*triples W w s := by
  obtain ⟨D, chosen, size⟩ := exists_subset_card_eq many
  have sub := chosen.trans (filter_subset (fun i => s i = 1) W)
  have single (i) (hi : i ∈ D) := (mem_filter.mp (chosen hi)).2
  let p (i j : I) := w (s i)/(s i:ℝ)/(s j:ℝ)
  let t (i j k : I) := p i j/(s k:ℝ)
  have p0 (i j : I) : 0 ≤ p i j := div_nonneg (div_nonneg (wNonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have t0 (i j k : I) : 0 ≤ t i j k := div_nonneg (p0 i j) (Nat.cast_nonneg _)
  have pS (i) (hi : i ∈ D) : (∑ j ∈ D.erase i, p i j) = 23 := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun j hj => by
      simp [p,single i hi,single j (mem_of_mem_erase hj),w])]
    simp [card_erase_of_mem hi,size]
  have tS (i) (hi : i ∈ D) (j) (hj : j ∈ D.erase i) :
      (∑ k ∈ (D.erase i).erase j, t i j k) = 22 := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun k hk => by
      simp [t,p,single i hi,single j (mem_of_mem_erase hj),
        single k (mem_of_mem_erase (mem_of_mem_erase hk)),w])]
    simp [card_erase_of_mem hi,card_erase_of_mem hj,size]
  have one (i) : D.erase i ⊆ W.erase i := erase_subset_erase _ sub
  have two (i j) : (D.erase i).erase j ⊆ (W.erase i).erase j := erase_subset_erase _ (one i)
  have pair : 552 ≤ pairs W w s := by
    rw [pairs_eq_nested]
    calc (552:ℝ) = ∑ i ∈ D, ∑ j ∈ D.erase i, p i j := by
                       rw [sum_congr rfl pS]; norm_num [size]
         _ ≤ ∑ i ∈ D, ∑ j ∈ W.erase i, p i j := sum_le_sum (fun i _ => sumSub (one i) _ (p0 i))
         _ ≤ _ := sumSub sub _ (fun i => sum_nonneg (fun j _ => p0 i j))
  have triple : 12144 ≤ triples W w s := by
    have inner (i) (hi : i ∈ D) : (∑ j ∈ D.erase i, ∑ k ∈ (D.erase i).erase j, t i j k) = 506 := by
      rw [sum_congr rfl (tS i hi)]; norm_num [card_erase_of_mem hi,size]
    unfold triples
    calc (12144:ℝ) = ∑ i ∈ D, ∑ j ∈ D.erase i, ∑ k ∈ (D.erase i).erase j, t i j k := by
                         rw [sum_congr rfl inner]; norm_num [size]
         _ ≤ ∑ i ∈ D, ∑ j ∈ D.erase i, ∑ k ∈ (W.erase i).erase j, t i j k :=
           sum_le_sum (fun i _ => sum_le_sum (fun j _ => sumSub (two i j) _ (t0 i j)))
         _ ≤ ∑ i ∈ D, ∑ j ∈ W.erase i, ∑ k ∈ (W.erase i).erase j, t i j k :=
           sum_le_sum (fun i _ => sumSub (one i) _ (fun j => sum_nonneg (fun k _ => t0 i j k)))
         _ ≤ _ := sumSub sub _ (fun i => sum_nonneg (fun j _ => sum_nonneg (fun k _ => t0 i j k)))
  linarith only [pair,triple]

theorem unitBound (W : Finset I) (L : I → Finset (Fin 41)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ ∏ i ∈ W, ((L i).card:ℝ) := by
  refine (sum_le_sum (s := starChoices W L) (fun g _ => wLeOne (missCount g))).trans_eq ?_
  have count : (starChoices W L).card = ∏ i ∈ W, (L i).card := by
    rw [starChoices,Fintype.card_piFinset]
    exact Finset.prod_coe_sort W (fun i => (L i).card)
  simp [count]

/-- It suffices to treat positive rows and fewer than 24 singleton rows. -/
theorem fromSmallRows (W : Finset I) (L : I → Finset (Fin 41))
    (small : (∀ i ∈ W, 0 < (L i).card) → (singles W L).card < 24 →
      (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
        (0.0709+0.001102*pairs W w (fun i => (L i).card)+0.0000325*triples W w (fun i => (L i).card))) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
      (0.0709+0.001102*pairs W w (fun i => (L i).card)+0.0000325*triples W w (fun i => (L i).card)) := by
  have one := unitBound W L
  by_cases hp : ∀ i ∈ W, 0 < (L i).card
  · by_cases hm : (singles W L).card < 24
    · exact small hp hm
    · have arr := manySingles W (fun i => (L i).card) (le_of_not_gt hm)
      simpa only [mul_one] using one.trans (le_mul_of_one_le_right
        (prod_nonneg (fun i (_ : i ∈ W) => (Nat.cast_nonneg (L i).card : (0:ℝ) ≤ _))) arr)
  · push Not at hp
    obtain ⟨i,hi,bad⟩ := hp
    have zero : (∏ v ∈ W, ((L v).card:ℝ)) = 0 := prod_eq_zero hi (by simp [show (L i).card = 0 by omega])
    rw [zero,zero_mul]
    exact zero ▸ one

end TriangleFreeTransition.Cap79ListRows
