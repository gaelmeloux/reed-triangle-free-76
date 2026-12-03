import Cap79Prefix
import UpperCount

namespace TriangleFreeTransition.Cap77MarkedMiss
open Finset

variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]

private theorem erasedChoices (W : Finset I) (L : I → Finset C) (c : C) :
    starChoices W (fun i => (L i).erase c) =
      (starChoices W L).filter (fun g => c ∈ univ \ univ.image g) := by
  classical
  ext g
  simp only [starChoices, Fintype.mem_piFinset, mem_erase, mem_filter, mem_sdiff,
    mem_univ, true_and, mem_image, not_exists]
  exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩,
    fun ⟨hL,hc⟩ i => ⟨hc i,hL i⟩⟩

/-- Each assignment divides its weight evenly among its missed colours.
The erased rows count precisely the assignments in the summand for one colour. -/
theorem markedMiss (W : Finset I) (L : I → Finset C) (w : ℕ → ℝ) (h0 : w 0 = 0) :
    (∑ g ∈ starChoices W L, w (missCount g)) =
      ∑ c : C, ∑ g ∈ starChoices W (fun i => (L i).erase c), w (missCount g) / missCount g := by
  classical
  calc
    _ = ∑ g ∈ starChoices W L, ∑ _c ∈ univ \ univ.image g,
          w (missCount g) / missCount g := by
      apply sum_congr rfl
      intro g _
      rw [sum_const, nsmul_eq_mul]
      change _ = (missCount g : ℝ) * (w (missCount g) / missCount g)
      by_cases hz : missCount g = 0
      · simp [hz,h0]
      · field_simp [Nat.cast_ne_zero.mpr hz]
    _ = ∑ g ∈ starChoices W L, ∑ c : C,
          if c ∈ univ \ univ.image g then w (missCount g) / missCount g else 0 := by
      simp only [←sum_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ c : C, ∑ g ∈ starChoices W L,
          if c ∈ univ \ univ.image g then w (missCount g) / missCount g else 0 := sum_comm
    _ = _ := by simp only [erasedChoices, sum_filter]

variable {q : ℕ}

/-- The row after deleting the chosen colour and numbering the other labels in order. -/
def remainingRow (c : Fin (q+1)) (A : Finset (Fin (q+1))) : Finset (Fin q) :=
  univ.filter (fun a => c.succAbove a ∈ A)

private theorem remainingCard (c : Fin (q+1)) (A : Finset (Fin (q+1))) :
    (remainingRow c A).card = (A.erase c).card := by
  classical
  have imageEq : (remainingRow c A).image c.succAbove = A.erase c := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨c.succAbove_ne y, (mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨hne,hin⟩ := mem_erase.mp hx
      obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hin⟩,rfl⟩
  rw [←imageEq,card_image_of_injective _ c.succAbove_right_injective]

private theorem remainingChoices (c : Fin (q+1)) (W : Finset I) (L : I → Finset (Fin (q+1))) :
    (starChoices W (fun i => remainingRow c (L i))).image (fun g i => c.succAbove (g i)) =
      starChoices W (fun i => (L i).erase c) := by
  classical
  ext h
  constructor
  · intro hh
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
    exact Fintype.mem_piFinset.mpr fun i => mem_erase.mpr
      ⟨c.succAbove_ne (g i), (mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2⟩
  · intro hh
    have hr (i : W) := mem_erase.mp (Fintype.mem_piFinset.mp hh i)
    choose g hg using fun i => Fin.exists_succAbove_eq (hr i).1
    refine mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr
      ⟨mem_univ _, (hg i).symm ▸ (hr i).2⟩), funext hg⟩

private theorem extraMiss {J : Type*} [Fintype J] (c : Fin (q+1)) (g : J → Fin q) :
    missCount (fun i => c.succAbove (g i)) = missCount g + 1 := by
  classical
  have eq : univ.image (fun i => c.succAbove (g i)) = (univ.image g).image c.succAbove :=
    by rw [image_image]; rfl
  have hi := card_le_univ (univ.image g)
  simp only [missCount,card_sdiff_of_subset (subset_univ _),eq,card_image_of_injective _
    c.succAbove_right_injective,card_univ,Fintype.card_fin] at hi ⊢
  omega

/-- The weight share of a specified missed colour when there are `k` other misses. -/
noncomputable def share (w : ℕ → ℝ) (k : ℕ) : ℝ := w (k+1) / ((k+1 : ℕ) : ℝ)

/-- Arbitrary lists including empty rows, with the conditional summands expressed
on the palette of one fewer colour. -/
theorem markedRemaining (W : Finset I) (L : I → Finset (Fin (q+1))) (w : ℕ → ℝ)
    (h0 : w 0 = 0) :
    (∑ g ∈ starChoices W L, w (missCount g)) =
      ∑ c : Fin (q+1), ∑ h ∈ starChoices W (fun i => remainingRow c (L i)),
        share w (missCount h) := by
  classical
  rw [markedMiss W L w h0]
  apply sum_congr rfl
  intro c _
  rw [←remainingChoices, sum_image]
  · exact sum_congr rfl fun h _ => by simp only [extraMiss,share]
  · intro a _ b _ eq
    exact funext fun i => c.succAbove_right_injective (congrFun eq i)

/-- Separate tracked sets and conditional means are allowed for each marked colour.
No probability division by a zero surviving row count is needed. -/
theorem markedBinomial (W : Finset I) (L : I → Finset (Fin (q+1))) (w : ℕ → ℝ)
    (h0 : w 0 = 0) (anti : Antitone (share w))
    (conv : Monotone (fun k => share w (k+1) - share w k))
    (K : Fin (q+1) → Finset (Fin q)) (p : Fin (q+1) → ℝ)
    (hp : ∀ c, 0 ≤ p c ∧ p c ≤ 1)
    (mean : ∀ c, ((K c).card : ℝ) * p c ≤
      ∑ a ∈ K c, ∏ i ∈ W, avoidCoupon (remainingRow c (L i)) a) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤
      ∑ c : Fin (q+1), (∏ i ∈ W, (((L i).erase c).card : ℝ)) *
        Cap79Prefix.binomial (K c).card (p c) (share w) := by
  classical
  rw [markedRemaining W L w h0]
  apply sum_le_sum
  intro c _
  simpa only [remainingCard] using Cap79Prefix.prefixBound W (fun i => remainingRow c (L i))
    (K c) (p c) (hp c) (share w) anti conv (mean c)

/-- The inherited seven-point mark has a decreasing convex conditional share. -/
theorem inheritedShape :
    Antitone (share UpperCount.w) ∧
      Monotone (fun k => share UpperCount.w (k+1) - share UpperCount.w k) := by
  have flat (n : ℕ) (h : 7 ≤ n) : share UpperCount.w n = 0 := by
    simp [share,UpperCount.wTail (n+1) (by omega)]
  constructor
  · apply antitone_nat_of_succ_le
    intro n
    by_cases small : n < 7
    · interval_cases n <;> norm_num [share,UpperCount.w]
    · rw [flat n (by omega),flat (n+1) (by omega)]
  · apply monotone_nat_of_le_succ
    intro n
    by_cases small : n < 7
    · interval_cases n <;> norm_num [share,UpperCount.w]
    · simp only [flat n (by omega),flat (n+1) (by omega),flat (n+1+1) (by omega),
        sub_self,le_refl]

end TriangleFreeTransition.Cap77MarkedMiss
