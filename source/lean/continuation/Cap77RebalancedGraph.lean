import Cap77NarrowBudget
import Cap77Product
import Cap77Growth

namespace TriangleFreeTransition.Cap77RebalancedGraph
open Finset PositiveMark UpperCount

variable {V : Type*} [DecidableEq V]

noncomputable def productCharge (U : Finset V) (s : V → ℕ) : ℝ :=
  (∏ i ∈ U, (1 + 2/(s i : ℝ))) / (2000*(61/41)^76)

noncomputable def price76 (U : Finset V) (s : V → ℕ) : ℝ :=
  Cap77NarrowBudget.price U s 0.07575 0.00368919 + productCharge U s

def Pays (U : Finset V) (L : V → Finset (Fin 40)) (p : ℝ) : Prop :=
  (∑ g ∈ starChoices U L, w (missCount g)) ≤ (∏ i ∈ U, ((L i).card : ℝ)) * p

/-- The local inputs apply only to positive-width rows, with all overlaps allowed. -/
def LowLaw (V : Type*) [DecidableEq V] : Prop :=
  ∀ U : Finset V, U.card ≤ 75 → ∀ L : V → Finset (Fin 40), (∀ i ∈ U, 0 < (L i).card) →
    Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057)

def FullLaw (V : Type*) [DecidableEq V] : Prop :=
  ∀ U : Finset V, U.card = 76 → ∀ L : V → Finset (Fin 40), (∀ i ∈ U, 0 < (L i).card) →
    Pays U L (price76 U (fun i => (L i).card))

noncomputable def uniformMark (U : Finset V) (L : V → Finset (Fin 40)) : ℝ :=
  (∑ g ∈ starChoices U L, w (missCount g)) / (∏ i ∈ U, ((L i).card : ℝ))

theorem paysOfMean (U : Finset V) (L : V → Finset (Fin 40)) (p : ℝ)
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (mean : (∑ g ∈ starChoices U L, w (missCount g)) / (∏ i ∈ U, ((L i).card : ℝ)) ≤ p) :
    Pays U L p := by
  have mass : 0 < ∏ i ∈ U, ((L i).card : ℝ) := prod_pos (fun i hi => by exact_mod_cast pos i hi)
  simpa only [Pays, mul_comm p] using (div_le_iff₀ mass).mp mean

theorem emptyPays (U : Finset V) (L : V → Finset (Fin 40)) (p : ℝ)
    (empty : ¬ ∀ i ∈ U, 0 < (L i).card) : Pays U L p := by
  classical
  push Not at empty
  obtain ⟨i, hi, empty⟩ := empty
  have zero : (L i).card = 0 := by omega
  have none : starChoices U L = ∅ := by
    apply card_eq_zero.mp
    rw [starChoices, Fintype.card_piFinset, prod_coe_sort U (fun j => (L j).card)]
    exact prod_eq_zero hi zero
  have mass : (∏ j ∈ U, ((L j).card : ℝ)) = 0 := prod_eq_zero hi (by simp [zero])
  simp [Pays, none, mass]

theorem costs :
    Cap77NarrowBudget.cost 75 0.0725 0.0057 = 21549314087/137842000000 ∧
    Cap77NarrowBudget.cost 76 0.07575 0.00368919 + 1/2000 =
      538789823198507/3446050000000000 ∧
    (0.15635 : ℝ) - 538789823198507/3446050000000000 =
      94301493/3446050000000000 ∧
    (538789823198507/3446050000000000 : ℝ) < 0.15635 := by
  norm_num [Cap77NarrowBudget.cost]

variable [Fintype V] (G : SimpleGraph V)

/-- Transfer the normalized product charge between exterior words and their
fillings. Its expectation costs at most 1/2000, including zero-mass words. -/
theorem weightedProduct (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (d : U.card ≤ 76)
    (budget : DeletionBudget G (Fin 40) (R ∪ U) U 4.1 w 0.15635) :
    (∑ f ∈ states (C:=Fin 40) G R, (∏ i ∈ U, ((available G R f i).card : ℝ)) *
      productCharge U (fun i => (available G R f i).card)) ≤
      (number G (Fin 40) (R ∪ U) : ℝ)/2000 := by
  classical
  let H := R ∪ U
  let s (Y : Finset V) (f : V → Fin 40) (i : V) := (available G Y f i).card
  have stable (f : V → Fin 40) :
      productCharge U (s H f) = productCharge U (s R (restrictState R f)) := by
    apply congrArg (fun z : ℝ => z/(2000*(61/41)^76))
    apply prod_congr rfl
    intro i hi
    have h : s H f i = s R (restrictState R f) i :=
      congrArg Finset.card (independentAvailable G R U i hi ind f)
    rw [h]
  have eq := independentObservable G R U apart ind
    (fun f (_ : U → Fin 40) => productCharge U (s R f))
  simp_rw [← stable] at eq
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod] at eq
  change (∑ f ∈ states (C:=Fin 40) G R, _ * productCharge U (s R f)) ≤ _
  rw [← eq]
  simp only [productCharge, ←sum_div]
  have b := Cap77Product.graphProduct G H U subset_union_right ind d budget
  have scaled := div_le_div_of_nonneg_right b (show 0 ≤ (2000 : ℝ)*(61/41)^76 by positivity)
  change _ ≤ (number G (Fin 40) H : ℝ)/2000
  simpa only [show (number G (Fin 40) H : ℝ)*(61/41)^76/(2000*(61/41)^76) =
    (number G (Fin 40) H : ℝ)/2000 by ring, s] using scaled

/-- The two degree ranges have separate payment coefficients. Every
exterior word at a prescribed degree is charged the same formula. -/
theorem exteriorMark (R U : Finset V) (v : V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i) (d : U.card ≤ 76)
    (budget : DeletionBudget G (Fin 40) (R ∪ U) U 4.1 w 0.15635)
    (low : LowLaw V) (full : FullLaw V) :
    exteriorMoment G (Fin 40) (R ∪ U) v w ≤ 0.15635 * number G (Fin 40) (R ∪ U) := by
  let Z : ℝ := number G (Fin 40) (R ∪ U)
  have nn : 0 ≤ Z := Nat.cast_nonneg _
  by_cases small : U.card ≤ 75
  · have avg := Cap77NarrowBudget.graphPrice G R U v apart ind nbr 75 small 0.0725 0.0057
      (by norm_num) budget (fun _ => 0) (fun h _ => by
        simp only [add_zero]
        by_cases pos : ∀ i ∈ U, 0 < (available G R h i).card
        · exact low U small _ pos
        exact emptyPays U _ _ pos)
    simp only [mul_zero, sum_const_zero, add_zero] at avg
    exact avg.trans ((mul_le_mul_of_nonneg_left Cap77NarrowBudget.degreeCosts.1.le nn).trans_eq
      (mul_comm Z 0.15635))
  have exactDegree : U.card = 76 := by omega
  have avg := Cap77NarrowBudget.graphPrice G R U v apart ind nbr 76 d 0.07575 0.00368919
    (by norm_num) budget (fun h => productCharge U (fun i => (available G R h i).card))
    (fun h _ => by
      by_cases pos : ∀ i ∈ U, 0 < (available G R h i).card
      · exact full U exactDegree _ pos
      exact emptyPays U _ _ pos)
  have product := weightedProduct G R U apart ind d budget
  have price : Cap77NarrowBudget.cost 76 0.07575 0.00368919 + 1/2000 ≤ 0.15635 :=
    costs.2.1 ▸ costs.2.2.2.le
  have paid := avg.trans (add_le_add le_rfl product)
  exact paid.trans (by change Z * _ + Z/2000 ≤ 0.15635 * Z
                       linarith only [mul_le_mul_of_nonneg_left price nn])

/-- The unnormalised growth estimate follows from the previously proved
averaged tangent, specialized to one positive fibre. -/
theorem rawGrowth (W : Finset V) (L : V → Finset (Fin 40)) :
    ((1+2.21978)*40-1.000251*W.card -
      (∑ i ∈ W, 1/((L i).card : ℝ)*(0.54978+1.66975*w (L i).card))) *
      (∏ i ∈ W, ((L i).card : ℝ)) ≤ 9.205306 * ∑ g ∈ starChoices W L, (missCount g : ℝ) := by
  classical
  by_cases pos : ∀ i ∈ W, 0 < (L i).card
  · have h := Cap77Growth.averagedTangent (J:=Unit) (fun _ => 1) (by simp) (by simp)
      W (fun _ => L) (fun _ => pos)
    simp only [univ_unique,sum_singleton,one_mul] at h
    have charge : (∑ i ∈ W, 1/((L i).card : ℝ)*(0.54978+1.66975*w (L i).card)) =
        0.54978*(∑ i ∈ W, 1/((L i).card : ℝ))+1.66975*(∑ i ∈ W, w (L i).card/((L i).card : ℝ)) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have count : ((starChoices W L).card : ℝ) = ∏ i ∈ W, ((L i).card : ℝ) := by
      rw [card_starChoices, Nat.cast_prod]
    rw [charge,sumMissCount W L pos,count]
    have total := mul_le_mul_of_nonneg_right h (prod_nonneg (s:=W) (f:=fun i => ((L i).card : ℝ))
      (fun i _ => Nat.cast_nonneg _))
    unfold starMean avoidCoupon at *
    linarith only [total]
  · push Not at pos
    obtain ⟨i, hi, empty⟩ := pos
    rw [prod_eq_zero (f:=fun j => ((L j).card : ℝ)) hi
      (show ((L i).card : ℝ) = 0 by simp [show (L i).card = 0 by omega]), mul_zero]
    positivity

theorem cap77OfSplitPrice [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (cap : ∀ i, G.degree i ≤ 77) (low : LowLaw V) (full : FullLaw V) : G.Colorable 40 := by
  classical
  let A (d : ℕ) : ℝ := (1+2.21978)*40-1.000251*d
  have counts : ∀ S : Finset V, 0 < number G (Fin 40) S ∧
      ∀ v ∈ S, (neighboursOn G S v).card < 77 →
        (4.1 : ℝ) * number G (Fin 40) (S.erase v) ≤ number G (Fin 40) S ∧
        exteriorMoment G (Fin 40) (S.erase v) v w ≤ 0.15635 * number G (Fin 40) (S.erase v) := by
    apply distributionCriterion G _ 77 cap (by norm_num : (0 : ℝ) < 4.1)
    intro S v vs budget
    let W := neighboursOn G S v
    let H := S.erase v
    let R := H \ W
    have sub : W ⊆ H := by
      intro j hj
      obtain ⟨js, hjv⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨(G.ne_of_adj hjv).symm, js⟩
    have apart : Disjoint R W := disjoint_sdiff_self_left
    have ind (i) (hi : i ∈ W) (j) (hj : j ∈ W) : ¬ G.Adj i j := by
      intro edge
      exact tri {v,i,j} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, edge⟩)
    have cover : R ∪ W = H := sdiff_union_of_subset sub
    have nbr (i) : i ∈ W ↔ i ∈ R ∪ W ∧ G.Adj v i := by
      rw [cover]
      exact ⟨fun hi => ⟨sub hi, (mem_filter.mp hi).2⟩,
        fun hi => mem_filter.mpr ⟨mem_of_mem_erase hi.1, hi.2⟩⟩
    have lo := averageStarLower (C:=Fin 40) G R W v apart ind nbr (A W.card) 9.205306
      (fun n => 1/(n : ℝ)*(0.54978+1.66975*w n)) (rawGrowth W)
    rw [cover, ← colouringsByAvailable (C:=Fin 40) G S v vs] at lo
    have charge := sumBudget G W H sub w wNonneg wLeOne (by norm_num) budget
      (by norm_num : (0 : ℝ) ≤ 0.54978) (by norm_num : (0 : ℝ) ≤ 1.66975) ind
    have compare : (A W.card-W.card*(1/4.1)*(0.54978+1.66975*0.15635)) *
        number G (Fin 40) H ≤ 9.205306 * number G (Fin 40) S := by
      linarith only [lo, charge]
    constructor
    · intro nz
      have allDegree : (W.card : ℝ) ≤ 77 := by
        exact_mod_cast (neighboursOn_le_degree G S v).trans (cap v)
      have positive : 0 < A W.card-W.card*(1/4.1)*(0.54978+1.66975*0.15635) := by
        dsimp only [A]
        linarith only [allDegree]
      exact Nat.cast_pos.mp (pos_of_mul_pos_right
        ((mul_pos positive (Nat.cast_pos.mpr nz)).trans_le compare)
        (by norm_num : (0 : ℝ) ≤ 9.205306))
    intro subfull
    have deg : W.card ≤ 76 := by change W.card < 77 at subfull; omega
    constructor
    · have near : (9.205306 : ℝ)*4.1 ≤ A W.card-W.card*(1/4.1)*(0.54978+1.66975*0.15635) := by
        have castDeg : (W.card : ℝ) ≤ 76 := by exact_mod_cast deg
        dsimp only [A]
        linarith only [castDeg]
      have growth := (mul_le_mul_of_nonneg_right near (Nat.cast_nonneg _)).trans compare
      rw [mul_assoc] at growth
      exact le_of_mul_le_mul_left growth (by norm_num : (0 : ℝ) < 9.205306)
    · have inherited : DeletionBudget G (Fin 40) (R ∪ W) W 4.1 w 0.15635 := cover ▸ budget
      simpa only [cover] using exteriorMark G R W v apart ind nbr deg inherited low full
  obtain ⟨f, hf⟩ := card_pos.mp (counts univ).1
  exact ⟨SimpleGraph.Coloring.mk f (fun {i j} edge =>
    ((mem_states G).mp hf).2 i (mem_univ _) j (mem_univ _) edge)⟩

/-- Normalized list laws may be proved separately for zero and positive
singleton counts at degree 76 because both use the identical full price. -/
theorem cap77OfUniformMeans [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (cap : ∀ i, G.degree i ≤ 77)
    (low : ∀ U : Finset V, U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) →
      uniformMark U L ≤ Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057)
    (zero : ∀ U : Finset V, U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → (∀ i ∈ U, (L i).card ≠ 1) →
      uniformMark U L ≤ price76 U (fun i => (L i).card))
    (singleton : ∀ U : Finset V, U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → (∃ i ∈ U, (L i).card = 1) →
      uniformMark U L ≤ price76 U (fun i => (L i).card)) : G.Colorable 40 := by
  apply cap77OfSplitPrice G tri cap
  · intro U d L pos
    exact paysOfMean U L _ pos (low U d L pos)
  intro U d L pos
  apply paysOfMean U L _ pos
  by_cases one : ∃ i ∈ U, (L i).card = 1
  · exact singleton U d L pos one
  exact zero U d L pos (fun i hi eq => one ⟨i, hi, eq⟩)

end TriangleFreeTransition.Cap77RebalancedGraph
