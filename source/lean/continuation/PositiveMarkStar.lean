import PositiveMarkInduction
import AveragedStar

namespace TriangleFreeTransition.PositiveMark
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Inhabited C]
variable (G : SimpleGraph V)
variable (R U : Finset V) (v : V) (apart : Disjoint R U)
  (ind : ∀ i ∈ U, ∀ j ∈ U, ¬G.Adj i j)
  (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i)

include apart ind nbr in
/-- Average an upper bound which is a product of functions of the neighbour list sizes. -/
theorem averageWeightUpper (A : ℝ) (w : ℕ → ℝ) (factor : ℕ → ℝ)
    (law : ∀ L : V → Finset C, (∑ g ∈ starChoices U L, w (missCount g)) ≤ A *
      ((∏ i ∈ U, ((L i).card : ℝ)) * ∏ i ∈ U, factor (L i).card)) :
    (∑ h ∈ states (C := C) G (R ∪ U), w (available G (R ∪ U) h v).card) ≤
      A * ∑ h ∈ states (C := C) G (R ∪ U), ∏ i ∈ U, factor (available G (R ∪ U) h i).card := by
  classical
  have lists := independentListWeight (C := C) G R U apart ind (fun s => ∏ i : U, factor (s i))
  have reindex (Y : Finset V) (f : V → C) :
      (∏ i : U, factor (available G Y f i).card) = ∏ i ∈ U, factor (available G Y f i).card :=
    prod_coe_sort U (fun i => factor (available G Y f i).card)
  simp_rw [reindex] at lists
  rw [rootObservable (C := C) G R U v apart ind nbr w,lists,mul_sum]
  exact sum_le_sum (fun f _ => law (available G R f))

/-- The linear charge follows by using the product bound on one neighbour at a time. -/
theorem sumBudget (H : Finset V) (hUH : U ⊆ H) (w : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) {l f a b : ℝ}
    (hf : 0 ≤ f) (budget : DeletionBudget G C H U l w f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (indep : ∀ i ∈ U, ∀ j ∈ U, ¬G.Adj i j) :
    (∑ h ∈ states (C := C) G H, ∑ i ∈ U, 1 / ((available G H h i).card : ℝ) *
      (a + b*w (available G H h i).card)) ≤
    (number G C H : ℝ) * U.card * (1/l) * (a+b*f) := by
  classical
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ U, (number G C H : ℝ) * (1/l) * (a+b*f) := by
      apply sum_le_sum
      intro i hi
      have sub := singleton_subset_iff.mpr hi
      have p := productBudget G C H {i} (sub.trans hUH)
        (fun x hx y hy => indep x (sub hx) y (sub hy)) w h0 h1 hf
        (fun T ht => budget T (ht.trans sub)) ha hb
      simp only [prod_singleton, sum_add_distrib, sum_const, nsmul_eq_mul,
        card_singleton, pow_one, mul_one] at p
      unfold number at *
      linarith only [p]
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- Two local inequalities on lists, and scalar budgets, imply ordinary colouring
    for graphs of unrestricted order. The mark can be any function into [0,1]. -/
theorem colourableOfLaws [DecidableRel G.Adj] (q D : ℕ) (hq : 0 < q)
    (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ D) (w : ℕ → ℝ)
    (w0 : ∀ n, 0 ≤ w n) (w1 : ∀ n, w n ≤ 1)
    (l f E a b c e : ℝ) (A B : ℕ → ℝ)
    (hl : 0 < l) (hf : 0 ≤ f) (hE : 0 < E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hB : ∀ d, 0 ≤ B d)
    (mean : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (A W.card - ∑ i ∈ W, 1/((L i).card : ℝ)*(a+b*w (L i).card)) *
        (∏ i ∈ W, ((L i).card : ℝ)) ≤ E * ∑ h ∈ starChoices W L, (missCount h : ℝ))
    (mark : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (∑ h ∈ starChoices W L, w (missCount h)) ≤ B W.card *
        ((∏ i ∈ W, ((L i).card : ℝ)) * ∏ i ∈ W, (1+1/((L i).card : ℝ)*(c+e*w (L i).card))))
    (full : ∀ d ≤ D, 0 < A d - d*(1/l)*(a+b*f))
    (near : ∀ d < D, E*l ≤ A d - d*(1/l)*(a+b*f))
    (moment : ∀ d < D, B d*((1-f)*(1+(1/l)*c)^d + f*(1+(1/l)*(c+e))^d) ≤ f) :
    G.Colorable q := by
  classical
  let : Inhabited (Fin q) := ⟨⟨0,hq⟩⟩
  have counts : ∀ S : Finset V, 0 < number G (Fin q) S ∧
      ∀ v ∈ S, (neighboursOn G S v).card < D →
        l * number G (Fin q) (S.erase v) ≤ number G (Fin q) S ∧
        exteriorMoment G (Fin q) (S.erase v) v w ≤ f * number G (Fin q) (S.erase v) := by
    apply distributionCriterion G _ D cap hl
    intro S v vs sparse
    let W := neighboursOn G S v
    let H := S.erase v
    let R := H \ W
    have sub : W ⊆ H := by
      intro j hj
      obtain ⟨js,hjv⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨(G.ne_of_adj hjv).symm,js⟩
    have apart : Disjoint R W := disjoint_sdiff_self_left
    have ind (i) (hi : i ∈ W) (j) (hj : j ∈ W) : ¬ G.Adj i j := by
      intro edge
      exact tri {v,i,j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,edge⟩)
    have cover : R ∪ W = H := sdiff_union_of_subset sub
    have nbr (i) : i ∈ W ↔ i ∈ R ∪ W ∧ G.Adj v i := by
      rw [cover]
      exact ⟨fun hi => ⟨sub hi,(mem_filter.mp hi).2⟩,fun hi => mem_filter.mpr ⟨mem_of_mem_erase hi.1,hi.2⟩⟩
    have lo := averageStarLower (C := Fin q) G R W v apart ind nbr (A W.card) E
      (fun n => 1/(n:ℝ)*(a+b*w n)) (mean W)
    rw [cover, ← colouringsByAvailable (C := Fin q) G S v vs] at lo
    have ch := sumBudget G W H sub w w0 w1 hf sparse ha hb ind
    have compare : (A W.card-W.card*(1/l)*(a+b*f))*number G (Fin q) H ≤ E*number G (Fin q) S := by
      linarith only [lo,ch]
    constructor
    · intro nz
      have pos := full W.card ((neighboursOn_le_degree G S v).trans (cap v))
      exact Nat.cast_pos.mp (pos_of_mul_pos_right ((mul_pos pos (Nat.cast_pos.mpr nz)).trans_le compare) hE.le)
    intro low
    constructor
    · have lower := (mul_le_mul_of_nonneg_right (near W.card low) (Nat.cast_nonneg _)).trans compare
      rw [mul_assoc] at lower
      exact le_of_mul_le_mul_left lower hE
    · have up := averageWeightUpper (C := Fin q) G R W v apart ind nbr (B W.card) w
        (fun n => 1+1/(n:ℝ)*(c+e*w n)) (mark W)
      rw [cover] at up
      have prod := productBudget G _ H W sub ind w w0 w1 hf sparse hc he
      have total := up.trans (mul_le_mul_of_nonneg_left prod (hB _))
      have nz : (0 : ℝ) ≤ number G (Fin q) H := Nat.cast_nonneg _
      have scaled := mul_le_mul_of_nonneg_right (moment W.card low) nz
      apply total.trans
      change _ ≤ f * (number G (Fin q) H : ℝ)
      linarith only [scaled]
  obtain ⟨paint, hp⟩ := card_pos.mp (counts univ).1
  exact ⟨SimpleGraph.Coloring.mk paint (fun {i j} edge =>
    ((mem_states G).mp hp).2 i (mem_univ _) j (mem_univ _) edge)⟩

end TriangleFreeTransition.PositiveMark
