import Cap77LowZero

namespace TriangleFreeTransition.Cap77SingletonLarge
open Finset UpperCount PairStar TripleStar

variable {I : Type*} [DecidableEq I]

def singletonRows (U : Finset I) (L : I → Finset (Fin 40)) : Finset I :=
  U.filter fun i => (L i).card = 1

/-- The selected singleton rows contribute their full ordered pairs and triples.
    Other rows have reciprocal width at least 1/40 on positive fibres. -/
private theorem largePayments (U B : Finset I) (sub : B ⊆ U) (cardB : B.card = 25)
    (s : I → ℕ) (singles : ∀ i ∈ B, s i = 1)
    (valid : ∀ i ∈ U, 0 < s i ∧ s i ≤ 40) :
    (25:ℝ) ≤ Cap77NarrowBudget.first U s ∧
    25*(24+((U.card:ℝ)-25)/40) ≤ pairs U w s ∧ 13800 ≤ triples U w s := by
  let x (i : I) := 1/(s i:ℝ)
  let y (i : I) := w (s i)/(s i:ℝ)
  have ny (i : I) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have xone (i : I) (hi : i ∈ B) : x i = 1 := by simp [x,singles i hi]
  have yone (i : I) (hi : i ∈ B) : y i = 1 := by simp [y,singles i hi,w]
  have xb : (∑ i ∈ B, x i) = 25 := by rw [sum_congr rfl xone]; simp [cardB]
  have yb : (∑ i ∈ B, y i) = 25 := by rw [sum_congr rfl yone]; simp [cardB]
  have xlo (i : I) (hi : i ∈ U) : (1:ℝ)/40 ≤ x i :=
    one_div_le_one_div_of_le (by exact_mod_cast (valid i hi).1) (by exact_mod_cast (valid i hi).2)
  have sumX := sum_le_sum (s:=U \ B) (fun i hi => xlo i (mem_sdiff.mp hi).1)
  have sumParts := sum_sdiff (f:=x) sub
  have cardRest : ((U \ B).card:ℝ) = (U.card:ℝ)-25 := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),cardB]
    norm_num
  simp only [sum_const,nsmul_eq_mul,cardRest] at sumX
  have totalX : (25:ℝ)+((U.card:ℝ)-25)/40 ≤ ∑ i ∈ U, x i := by
    rw [←sumParts,xb]
    linarith only [sumX]
  refine ⟨?_,?_,?_⟩
  · unfold Cap77NarrowBudget.first
    change (25:ℝ) ≤ ∑ i ∈ U, y i
    rw [←yb]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => ny i
  · rw [pairs_eq_nested]
    change (25:ℝ)*(24+((U.card:ℝ)-25)/40) ≤ ∑ i ∈ U, ∑ j ∈ U.erase i, y i/(s j:ℝ)
    have row (i : I) (hi : i ∈ B) : 24+((U.card:ℝ)-25)/40 ≤ ∑ j ∈ U.erase i, y i/(s j:ℝ) := by
      rw [yone i hi]
      change _ ≤ ∑ j ∈ U.erase i, x j
      have sumErase := sum_erase_add U x (sub hi)
      rw [xone i hi] at sumErase
      linarith only [totalX,sumErase]
    calc
      _ = ∑ _ ∈ B, (24+((U.card:ℝ)-25)/40) := by simp [cardB]; ring
      _ ≤ ∑ i ∈ B, ∑ j ∈ U.erase i, y i/(s j:ℝ) := sum_le_sum row
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sum_nonneg fun j _ =>
        div_nonneg (ny i) (Nat.cast_nonneg _)
  · unfold triples
    let row (i j k : I) := y i/(s j:ℝ)/(s k:ℝ)
    have nrow (i j k) : 0 ≤ row i j k := div_nonneg (div_nonneg (ny i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have mono : (∑ i ∈ B, ∑ j ∈ B.erase i, ∑ k ∈ (B.erase i).erase j, row i j k) ≤
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, row i j k := by
      calc
        _ ≤ ∑ i ∈ B, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, row i j k := by
          apply sum_le_sum
          intro i _
          have smaller : B.erase i ⊆ U.erase i := erase_subset_erase i sub
          calc
            _ ≤ ∑ j ∈ B.erase i, ∑ k ∈ (U.erase i).erase j, row i j k := by
              apply sum_le_sum
              intro j _
              exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase j smaller) fun k _ _ => nrow i j k
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg smaller fun j _ _ => sum_nonneg fun k _ => nrow i j k
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sum_nonneg fun j _ => sum_nonneg fun k _ => nrow i j k
    refine le_trans ?_ mono
    have outer (i : I) (hi : i ∈ B) : (552:ℝ) = ∑ j ∈ B.erase i, ∑ k ∈ (B.erase i).erase j, row i j k := by
      have inner (j : I) (hj : j ∈ B.erase i) : (23:ℝ) = ∑ k ∈ (B.erase i).erase j, row i j k := by
        rw [sum_congr rfl (fun k hk => show row i j k = (1:ℝ) by
          simp [row,yone i hi,singles j (mem_of_mem_erase hj),singles k (mem_of_mem_erase (mem_of_mem_erase hk))])]
        simp [card_erase_of_mem hj,card_erase_of_mem hi,cardB]
      rw [←sum_congr rfl inner]
      norm_num [card_erase_of_mem hi,cardB]
    rw [←sum_congr rfl outer]
    norm_num [cardB]

private theorem paysOfPointwise (U : Finset I) (L : I → Finset (Fin 40)) (p : ℝ)
    (bound : ∀ g : U → Fin 40, w (missCount g) ≤ p) : Cap77RebalancedGraph.Pays U L p := by
  have count : (starChoices U L).card = ∏ i ∈ U, (L i).card := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun j => (L j).card)]
  unfold Cap77RebalancedGraph.Pays
  calc
    _ ≤ ∑ g ∈ starChoices U L, p := sum_le_sum fun g _ => bound g
    _ = _ := by rw [sum_const,nsmul_eq_mul,count,Nat.cast_prod]

private theorem atLeastUnit (U : Finset I) (L : I → Finset (Fin 40)) {p : ℝ} (unit : 1 ≤ p) :
    Cap77RebalancedGraph.Pays U L p :=
  paysOfPointwise U L p (fun g => (wLeOne (missCount g)).trans unit)

/-- Up to 37 rows a filling misses at least three labels. The base low price
    alone pays the mark, independently of the singleton count. -/
theorem rawFew (U : Finset I) (size : U.card ≤ 37) (L : I → Finset (Fin 40)) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  let s (i : I) := (L i).card
  let y (i : I) := w (s i)/(s i:ℝ)
  have ny (i : I) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have first : 0 ≤ Cap77NarrowBudget.first U s := sum_nonneg fun i _ => ny i
  have pair : 0 ≤ pairs U w s := by
    rw [pairs_eq_nested]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg (ny i) (Nat.cast_nonneg _)
  have triple : 0 ≤ triples U w s := by
    unfold triples
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      div_nonneg (div_nonneg (ny i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have price : (0.0725:ℝ) ≤ Cap77NarrowBudget.price U s 0.0725 0.0057 := by
    unfold Cap77NarrowBudget.price
    linarith only [first,pair,triple]
  apply paysOfPointwise
  intro g
  have count := card_image_le (s := (univ : Finset U)) (f := g)
  rw [card_univ,Fintype.card_coe] at count
  have misses : 3 ≤ missCount g := by
    unfold missCount
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  refine le_trans ?_ price
  by_cases tail : 8 ≤ missCount g
  · rw [wTail _ tail]; norm_num
  · interval_cases (missCount g) <;> norm_num [w]

private theorem widthPayments (U : Finset I) (L : I → Finset (Fin 40))
    (positive : ∀ i ∈ U, 0 < (L i).card) (large : 25 ≤ (singletonRows U L).card) :
    let s (i : I) := (L i).card
    (25:ℝ) ≤ Cap77NarrowBudget.first U s ∧
    25*(24+((U.card:ℝ)-25)/40) ≤ pairs U w s ∧ 13800 ≤ triples U w s := by
  obtain ⟨B,hB,cardB⟩ := exists_subset_card_eq large
  exact largePayments U B (fun i hi => (mem_filter.mp (hB hi)).1) cardB
    (fun i => (L i).card) (fun i hi => (mem_filter.mp (hB hi)).2)
    (fun i hi => ⟨positive i hi,by simpa using card_le_card (subset_univ (L i))⟩)

/-- Twenty-five singleton rows suffice for the low price at every degree. -/
theorem rawLow (U : Finset I) (L : I → Finset (Fin 40)) (large : 25 ≤ (singletonRows U L).card) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  by_cases positive : ∀ i ∈ U, 0 < (L i).card
  · have cardU : (25:ℝ) ≤ U.card := by
      exact_mod_cast large.trans (card_le_card (filter_subset _ _))
    obtain ⟨first,pair,triple⟩ := widthPayments U L positive large
    apply atLeastUnit
    unfold Cap77NarrowBudget.price
    linarith only [cardU,first,pair,triple]
  · exact Cap77RebalancedGraph.emptyPays U L _ positive

/-- At degree 76 the same threshold works after counting mixed ordered pairs. -/
theorem rawTop (U : Finset I) (degree : U.card = 76) (L : I → Finset (Fin 40))
    (large : 25 ≤ (singletonRows U L).card) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) := by
  by_cases positive : ∀ i ∈ U, 0 < (L i).card
  · obtain ⟨first,pair,triple⟩ := widthPayments U L positive large
    rw [degree] at pair
    apply atLeastUnit
    have charge : 0 ≤ Cap77RebalancedGraph.productCharge U (fun i => (L i).card) := by
      unfold Cap77RebalancedGraph.productCharge
      have pos : 0 ≤ ∏ i ∈ U, (1+2/((L i).card:ℝ)) := prod_nonneg fun i _ => by positivity
      positivity
    unfold Cap77RebalancedGraph.price76 Cap77NarrowBudget.price
    linarith only [first,pair,triple,charge]
  · exact Cap77RebalancedGraph.emptyPays U L _ positive

/-- The cap-77 graph theorem requires only the middle positive-singleton sectors. -/
theorem cap77OfMiddleSingletons {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 38 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 1 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 24 →
        Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 1 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 24 →
        Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  have memToCard (U : Finset V) (L : V → Finset (Fin 40))
      (occurs : ∃ i ∈ U, (L i).card = 1) : 1 ≤ (singletonRows U L).card := by
    obtain ⟨i,hi,one⟩ := occurs
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,one⟩⟩
  apply Cap77LowZero.cap77OfSingletonSectors G tri cap
  · intro U _ d₂ L pos occurs
    by_cases few : U.card ≤ 37
    · exact rawFew U few L
    by_cases large : 25 ≤ (singletonRows U L).card
    · exact rawLow U L large
    · exact low U (by omega) d₂ L pos (memToCard U L occurs) (by omega)
  · intro U d L pos occurs
    by_cases large : 25 ≤ (singletonRows U L).card
    · exact rawTop U d L large
    · exact top U d L pos (memToCard U L occurs) (by omega)

end TriangleFreeTransition.Cap77SingletonLarge
