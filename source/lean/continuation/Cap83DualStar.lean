import Mathlib
import PositiveMarkStar

namespace TriangleFreeTransition.PairStar
open Finset PositiveMark

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable [Fintype C] [DecidableEq C] [Inhabited C] (G : SimpleGraph V)

/-- The diagonal is excluded because deletion of a vertex cancels only one list denominator. -/
noncomputable def pairs (U : Finset V) (w : ℕ → ℝ) (s : V → ℕ) : ℝ :=
  ∑ p ∈ U.offDiag, w (s p.1) / (s p.1 : ℝ) / (s p.2 : ℝ)

omit [Fintype V] in
theorem pairs_eq_nested (U : Finset V) (w : ℕ → ℝ) (s : V → ℕ) :
    pairs U w s = ∑ j ∈ U, ∑ i ∈ U.erase j, w (s j)/(s j : ℝ)/(s i : ℝ) := by
  classical
  have off : U.offDiag = (U ×ˢ U).filter (fun p => p.1 ≠ p.2) := by ext; simp [and_assoc]
  rw [pairs,off,sum_filter,sum_product]
  apply sum_congr rfl
  intro j _
  have er : U.erase j = U.filter (fun i => j ≠ i) := by ext i; simp [ne_comm,and_comm]
  rw [er,sum_filter]

/-- Each ordered pair of different neighbours permits two deletions and one retained mark. -/
theorem pairsBudget (H U : Finset V) (sub : U ⊆ H)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hw' : ∀ n, w n ≤ 1) {l f : ℝ} (hf : 0 ≤ f)
    (budget : DeletionBudget G C H U l w f) :
    (∑ h ∈ states (C := C) G H, pairs U w (fun i => (available G H h i).card)) ≤
      (number G C H : ℝ) * U.offDiag.card * (1/l)^2 * f := by
  classical
  unfold pairs
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ U.offDiag, f * ((1/l)^2 * number G C H) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
      have incl : ({i,j} : Finset V) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
      have ⟨ratio, mark⟩ := budget {i,j} incl
      have kept := retainMark G C H {i,j} {i} (incl.trans sub) (by simp)
        (fun u hu v hv => ind u (incl hu) v (incl hv)) i (by simp) w hw hw'
      have h := kept.trans ((mark i (by simp)).trans (mul_le_mul_of_nonneg_left ratio hf))
      simpa [hne, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- The conditional law is averaged with the exact exterior multiplicities. -/
theorem averagePairs (R U : Finset V) (v : V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i)
    (w : ℕ → ℝ) (b c : ℝ)
    (law : ∀ L : V → Finset C, (∑ g ∈ starChoices U L, w (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) * (b+c*pairs U w (fun i => (L i).card))) :
    exteriorMoment G C (R ∪ U) v w ≤
      (number G C (R ∪ U) : ℝ)*b +
      c * ∑ h ∈ states (C := C) G (R ∪ U), pairs U w (fun i => (available G (R ∪ U) h i).card) := by
  classical
  let F (Y : Finset V) (h : V → C) := b+c*pairs U w (fun i => (available G Y h i).card)
  have stable (h : V → C) : F (R ∪ U) h = F R (restrictState R h) := by
    unfold F pairs
    congr 2
    apply sum_congr rfl
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp
    dsimp only
    rw [independentAvailable G R U p.1 h₁ ind, independentAvailable G R U p.2 h₂ ind]
  have total := independentObservable G R U apart ind (fun h _ => F R h)
  simp_rw [← stable] at total
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod] at total
  have result : exteriorMoment G C (R ∪ U) v w ≤ ∑ h ∈ states G (R ∪ U), F (R ∪ U) h := by
    unfold exteriorMoment
    rw [rootObservable G R U v apart ind nbr w,total]
    exact sum_le_sum (fun h _ => law (available G R h))
  simpa only [F,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,number] using result

/-- A conditional quadratic estimate on the lists gives a colouring at arbitrary graph order. -/
theorem colourableOfPairs [DecidableRel G.Adj] (q D : ℕ) (hq : 0 < q)
    (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ D) (w : ℕ → ℝ)
    (w0 : ∀ n, 0 ≤ w n) (w1 : ∀ n, w n ≤ 1)
    (l f E a e b c : ℝ) (A : ℕ → ℝ)
    (hl : 0 < l) (hf : 0 ≤ f) (hE : 0 < E)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hc : 0 ≤ c)
    (mean : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (A W.card - ∑ i ∈ W, 1/((L i).card : ℝ)*(a+e*w (L i).card)) *
        (∏ i ∈ W, ((L i).card : ℝ)) ≤ E * ∑ g ∈ starChoices W L, (missCount g : ℝ))
    (mark : ∀ (W : Finset V), W.card < D → ∀ L : V → Finset (Fin q),
      (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card : ℝ)) *
        (b+c*pairs W w (fun i => (L i).card)))
    (full : ∀ d ≤ D, 0 < A d - d*(1/l)*(a+e*f))
    (near : ∀ d < D, E*l ≤ A d - d*(1/l)*(a+e*f))
    (moment : b+c*(((D-1)*(D-2) : ℕ) : ℝ)*(1/l)^2*f ≤ f) :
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
      exact tri {v,i,j} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,edge⟩)
    have cover : R ∪ W = H := sdiff_union_of_subset sub
    have nbr (i) : i ∈ W ↔ i ∈ R ∪ W ∧ G.Adj v i := by
      rw [cover]
      exact ⟨fun hi => ⟨sub hi,(mem_filter.mp hi).2⟩,
        fun hi => mem_filter.mpr ⟨mem_of_mem_erase hi.1,hi.2⟩⟩
    have lo := averageStarLower (C := Fin q) G R W v apart ind nbr (A W.card) E
      (fun n => 1/(n:ℝ)*(a+e*w n)) (mean W)
    rw [cover, ← colouringsByAvailable (C := Fin q) G S v vs] at lo
    have cost := sumBudget G W H sub w w0 w1 hf sparse ha he ind
    have compare : (A W.card-W.card*(1/l)*(a+e*f))*number G (Fin q) H ≤ E*number G (Fin q) S := by
      linarith only [lo,cost]
    constructor
    · intro nz
      have pos := full W.card ((neighboursOn_le_degree G S v).trans (cap v))
      exact Nat.cast_pos.mp (pos_of_mul_pos_right ((mul_pos pos (Nat.cast_pos.mpr nz)).trans_le compare) hE.le)
    intro low
    constructor
    · have lower := (mul_le_mul_of_nonneg_right (near W.card low) (Nat.cast_nonneg _)).trans compare
      rw [mul_assoc] at lower
      exact le_of_mul_le_mul_left lower hE
    · have avg := averagePairs (C := Fin q) G R W v apart ind nbr w b c (mark W low)
      rw [cover] at avg
      have paired := pairsBudget (C := Fin q) G H W sub ind w w0 w1 hf sparse
      have upper := avg.trans (add_le_add_right (mul_le_mul_of_nonneg_left paired hc) _)
      have lowW : W.card < D := low
      have nBound : W.offDiag.card ≤ (D-1)*(D-2) := by
        rw [offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul (by omega) (by omega)
      have bound : (W.offDiag.card : ℝ) ≤ (((D-1)*(D-2) : ℕ) : ℝ) := by exact_mod_cast nBound
      have factor : 0 ≤ c * (1 / l)^2 * f := by positivity
      have m := mul_le_mul_of_nonneg_right bound factor
      have small : b+c*W.offDiag.card*(1/l)^2*f ≤ f := by linarith only [m,moment]
      have n0 : (0 : ℝ) ≤ number G (Fin q) H := Nat.cast_nonneg _
      have scaled := mul_le_mul_of_nonneg_right small n0
      change exteriorMoment G (Fin q) H v w ≤ f * (number G (Fin q) H : ℝ)
      linarith only [upper, scaled]
  obtain ⟨paint, hp⟩ := card_pos.mp (counts univ).1
  exact ⟨SimpleGraph.Coloring.mk paint (fun {i j} edge =>
    ((mem_states G).mp hp).2 i (mem_univ _) j (mem_univ _) edge)⟩

end TriangleFreeTransition.PairStar
