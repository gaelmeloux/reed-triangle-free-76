import Cap83DualStar

namespace TriangleFreeTransition.TripleStar
open Finset PositiveMark PairStar

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable [Fintype C] [DecidableEq C] [Inhabited C] (G : SimpleGraph V)

/-- Ordered triples with one retained mark and three distinct row denominators. -/
noncomputable def triples (U : Finset V) (w : ℕ → ℝ) (s : V → ℕ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
    w (s i) / (s i : ℝ) / (s j : ℝ) / (s k : ℝ)

theorem triplesBudget (H U : Finset V) (sub : U ⊆ H)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hw' : ∀ n, w n ≤ 1) {l f : ℝ} (hf : 0 ≤ f)
    (budget : DeletionBudget G C H U l w f) :
    (∑ h ∈ states (C := C) G H, triples U w (fun i => (available G H h i).card)) ≤
      (number G C H : ℝ) * ((U.card*(U.card-1)*(U.card-2) : ℕ) : ℝ) * (1/l)^3 * f := by
  classical
  unfold triples
  rw [sum_comm]
  let B := f*((1/l)^3*number G C H)
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ _k ∈ (U.erase i).erase j, B := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      obtain ⟨ji,jU⟩ := mem_erase.mp hj
      obtain ⟨kj,kiU⟩ := mem_erase.mp hk
      obtain ⟨ki,kU⟩ := mem_erase.mp kiU
      have incl : ({i,j,k} : Finset V) ⊆ U :=
        insert_subset hi (insert_subset jU (singleton_subset_iff.mpr kU))
      have ⟨ratio, mark⟩ := budget {i,j,k} incl
      have kept := retainMark G C H {i,j,k} {i} (incl.trans sub) (by simp)
        (fun u hu v hv => ind u (incl hu) v (incl hv)) i (by simp) w hw hw'
      have h := kept.trans ((mark i (by simp)).trans (mul_le_mul_of_nonneg_left ratio hf))
      simpa [B,Ne.symm ji,Ne.symm ki,Ne.symm kj,ji,ki,kj,
        div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
    _ = _ := by
      have two (i) (hi : i ∈ U) (j) (hj : j ∈ U.erase i) :
          ((U.erase i).erase j).card = U.card-2 := by simp [card_erase_of_mem hj,card_erase_of_mem hi]; omega
      have middle (i) (hi : i ∈ U) :
          (∑ j ∈ U.erase i, ∑ _k ∈ (U.erase i).erase j, B) =
            ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) * B := by
        simp only [sum_const,nsmul_eq_mul]
        rw [sum_congr rfl (fun j hj => by rw [two i hi j hj])]
        simp [card_erase_of_mem hi,mul_assoc]
      rw [sum_congr rfl middle]
      simp only [sum_const,nsmul_eq_mul,Nat.cast_mul,B]
      ring

/-- The conditional law is averaged with the exact exterior multiplicities. -/
theorem averagePairsTriples (R U : Finset V) (v : V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i)
    (w : ℕ → ℝ) (b c k : ℝ)
    (law : ∀ L : V → Finset C, (∑ g ∈ starChoices U L, w (missCount g)) ≤
      (∏ i ∈ U, ((L i).card : ℝ)) * (b+c*pairs U w (fun i => (L i).card)+k*triples U w (fun i => (L i).card))) :
    exteriorMoment G C (R ∪ U) v w ≤
      (number G C (R ∪ U) : ℝ)*b +
      c * (∑ h ∈ states (C := C) G (R ∪ U), pairs U w (fun i => (available G (R ∪ U) h i).card)) +
      k * ∑ h ∈ states (C := C) G (R ∪ U), triples U w (fun i => (available G (R ∪ U) h i).card) := by
  classical
  let F (Y : Finset V) (h : V → C) := b+c*pairs U w (fun i => (available G Y h i).card) + k*triples U w (fun i => (available G Y h i).card)
  have stable (h : V → C) : F (R ∪ U) h = F R (restrictState R h) := by
    have eq (i) (hi : i ∈ U) := independentAvailable G R U i hi ind h
    unfold F
    refine congrArg₂ (·+·) (congrArg (fun x : ℝ => b+c*x) ?_) (congrArg (fun x : ℝ => k*x) ?_)
    · unfold pairs
      apply sum_congr rfl
      intro p hp
      obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp
      dsimp only
      rw [eq _ h₁, eq _ h₂]
    · unfold triples
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro t ht
      dsimp only
      rw [eq i hi,eq j (mem_of_mem_erase hj),eq t (mem_of_mem_erase (mem_of_mem_erase ht))]
  have total := independentObservable G R U apart ind (fun h _ => F R h)
  simp_rw [← stable] at total
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod] at total
  have result : exteriorMoment G C (R ∪ U) v w ≤ ∑ h ∈ states G (R ∪ U), F (R ∪ U) h := by
    unfold exteriorMoment
    rw [rootObservable G R U v apart ind nbr w,total]
    exact sum_le_sum (fun h _ => law (available G R h))
  simpa only [F,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,number] using result

/-- A quadratic and cubic list bound gives ordinary colourability at arbitrary order. -/
theorem colourableOfPairsTriples [DecidableRel G.Adj] (q D : ℕ) (hq : 0 < q)
    (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ D) (w : ℕ → ℝ)
    (w0 : ∀ n, 0 ≤ w n) (w1 : ∀ n, w n ≤ 1)
    (l f E a e b c k : ℝ) (A : ℕ → ℝ)
    (hl : 0 < l) (hf : 0 ≤ f) (hE : 0 < E)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (mean : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (A W.card - ∑ i ∈ W, 1/((L i).card : ℝ)*(a+e*w (L i).card)) *
        (∏ i ∈ W, ((L i).card : ℝ)) ≤ E * ∑ g ∈ starChoices W L, (missCount g : ℝ))
    (mark : ∀ (W : Finset V), W.card < D → ∀ L : V → Finset (Fin q),
      (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card : ℝ)) *
        (b+c*pairs W w (fun i => (L i).card)+k*triples W w (fun i => (L i).card)))
    (full : ∀ d ≤ D, 0 < A d - d*(1/l)*(a+e*f))
    (near : ∀ d < D, E*l ≤ A d - d*(1/l)*(a+e*f))
    (moment : b+c*(((D-1)*(D-2) : ℕ) : ℝ)*(1/l)^2*f +
      k*(((D-1)*(D-2)*(D-3) : ℕ) : ℝ)*(1/l)^3*f ≤ f) :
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
    · have avg := averagePairsTriples (C := Fin q) G R W v apart ind nbr w b c k (mark W low)
      rw [cover] at avg
      have ep := pairsBudget (C := Fin q) G H W sub ind w w0 w1 hf sparse
      have et := triplesBudget (C := Fin q) G H W sub ind w w0 w1 hf sparse
      have lowW : W.card < D := low
      have nBound : W.offDiag.card ≤ (D-1)*(D-2) := by
        rw [offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul (by omega) (by omega)
      have n3 : W.card*(W.card-1)*(W.card-2) ≤ (D-1)*(D-2)*(D-3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have nn : (0:ℝ) ≤ number G (Fin q) H := Nat.cast_nonneg _
      have pbound := mul_le_mul_of_nonneg_right (show (W.offDiag.card : ℝ) ≤
        (((D-1)*(D-2) : ℕ) : ℝ) by exact_mod_cast nBound)
        (show 0 ≤ c*(1/l)^2*f*(number G (Fin q) H) by positivity)
      have tbound := mul_le_mul_of_nonneg_right (show
          ((W.card*(W.card-1)*(W.card-2) : ℕ) : ℝ) ≤ (((D-1)*(D-2)*(D-3) : ℕ) : ℝ) by exact_mod_cast n3)
        (show 0 ≤ k*(1/l)^3*f*(number G (Fin q) H) by positivity)
      change exteriorMoment G (Fin q) H v w ≤ f * (number G (Fin q) H : ℝ)
      linarith only [avg,mul_le_mul_of_nonneg_left ep hc,mul_le_mul_of_nonneg_left et hk,
        pbound,tbound,mul_le_mul_of_nonneg_right moment nn]
  obtain ⟨paint, hp⟩ := card_pos.mp (counts univ).1
  exact ⟨SimpleGraph.Coloring.mk paint (fun {i j} edge =>
    ((mem_states G).mp hp).2 i (mem_univ _) j (mem_univ _) edge)⟩

end TriangleFreeTransition.TripleStar
