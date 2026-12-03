import MarkedStarGraph
import DistributionKernel

namespace TriangleFreeTransition.PositiveMark
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (C : Type*) [Fintype C] [DecidableEq C] [Inhabited C]

/-- Sum over colourings of H of an arbitrary weight on the number of colours left at j. -/
noncomputable def exteriorMoment (H : Finset V) (j : V) (w : ℕ → ℝ) : ℝ :=
  ∑ f ∈ states (C := C) G H, w (available G H f j).card

/-- Information inherited by a single independent neighbourhood when the centre is deleted. -/
def DeletionBudget (H U : Finset V) (l : ℝ) (w : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ T ⊆ U, (number G C (H \ T) : ℝ) ≤ (1/l)^T.card * number G C H ∧
    ∀ j ∈ T, exteriorMoment G C (H \ T) j w ≤ ρ * number G C (H \ T)

private lemma subsetBudget (S : Finset V) (v : V) (vs : v ∈ S)
    (D : ℕ) (cap : ∀ j, G.degree j ≤ D) {l ρ : ℝ} {w : ℕ → ℝ} (hl : 0 < l)
    (ih : ∀ W ⊂ S, ∀ j ∈ W, (neighboursOn G W j).card < D →
      l * number G C (W.erase j) ≤ number G C W ∧
      exteriorMoment G C (W.erase j) j w ≤ ρ * number G C (W.erase j)) :
    DeletionBudget G C (S.erase v) (neighboursOn G S v) l w ρ := by
  classical
  let H := S.erase v
  let U := neighboursOn G S v
  have present {j : V} (hj : j ∈ U) : j ∈ H := by
    obtain ⟨js,e⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨(G.ne_of_adj e).symm,js⟩
  have inherited {W : Finset V} (wh : W ⊆ H) {j : V} (ju : j ∈ U) (jw : j ∈ W) :
      l * number G C (W.erase j) ≤ number G C W ∧
      exteriorMoment G C (W.erase j) j w ≤ ρ * number G C (W.erase j) := by
    have e := ((mem_filter.mp ju).2 : G.Adj v j).symm
    have gone : v ∉ W := fun h => (mem_erase.mp (wh h)).1 rfl
    have strict : neighboursOn G W j ⊂ neighboursOn G S j := by
      apply ssubset_iff_subset_ne.mpr
      constructor
      · exact filter_subset_filter _ (wh.trans (erase_subset ..))
      · intro eq
        have vh : v ∈ neighboursOn G S j := mem_filter.mpr ⟨vs,e⟩
        rw [← eq] at vh
        exact gone (mem_filter.mp vh).1
    exact ih W (Finset.ssubset_of_subset_of_ssubset wh (erase_ssubset vs)) j jw
      ((card_lt_card strict).trans_le ((neighboursOn_le_degree G S j).trans (cap j)))
  have ratio (T : Finset V) (sub : T ⊆ U) :
      (number G C (H \ T) : ℝ) ≤ (1/l)^T.card * number G C H := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T fresh hyp =>
      have tu : T ⊆ U := (subset_insert i T).trans sub
      have born := present (sub (mem_insert_self i T))
      have bound := (inherited (sdiff_subset : H \ T ⊆ H) (sub (mem_insert_self i T))
        (mem_sdiff.mpr ⟨born,fresh⟩)).1
      have erased : H \ insert i T = (H \ T).erase i := by ext j; simp; tauto
      rw [erased,card_insert_of_notMem fresh,pow_succ]
      have first : (number G C ((H \ T).erase i) : ℝ) ≤ (1/l) * number G C (H \ T) := by
        rw [one_div,inv_mul_eq_div]
        exact (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using bound)
      exact first.trans ((mul_le_mul_of_nonneg_left (hyp tu) (by positivity : 0 ≤ 1/l)).trans_eq (by ring))
  intro T sub
  refine ⟨ratio T sub, ?_⟩
  intro j jt
  have ju := sub jt
  have wh : insert j (H \ T) ⊆ H := insert_subset (present ju) sdiff_subset
  have bound := (inherited wh ju (mem_insert_self j _)).2
  simpa only [erase_insert (show j ∉ H \ T from fun h => (mem_sdiff.mp h).2 jt)] using bound

/-- Strong induction with growth and an arbitrary marked observable at each vertex below the cap.
Full degree requires only an extension somewhere. No graph order bound is imposed. -/
theorem distributionCriterion (D : ℕ) (cap : ∀ j, G.degree j ≤ D) {l ρ : ℝ} {w : ℕ → ℝ} (hl : 0 < l)
    (localBound : ∀ S : Finset V, ∀ v ∈ S,
      DeletionBudget G C (S.erase v) (neighboursOn G S v) l w ρ →
      (0 < number G C (S.erase v) → 0 < number G C S) ∧
      ((neighboursOn G S v).card < D →
        l * number G C (S.erase v) ≤ number G C S ∧
        exteriorMoment G C (S.erase v) v w ≤ ρ * number G C (S.erase v))) :
    ∀ S : Finset V, 0 < number G C S ∧
      ∀ v ∈ S, (neighboursOn G S v).card < D →
        l * number G C (S.erase v) ≤ number G C S ∧
        exteriorMoment G C (S.erase v) v w ≤ ρ * number G C (S.erase v) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    have step (v : V) (vs : v ∈ S) := localBound S v vs
      (subsetBudget G C S v vs D cap hl (fun W ws => (ih W ws).2))
    refine ⟨?_,fun v vs => (step v vs).2⟩
    by_cases emp : S = ∅
    · subst S
      exact card_pos.mpr ⟨fun _ => default,(mem_states G).mpr ⟨by simp,by simp⟩⟩
    obtain ⟨v,vs⟩ := ne_empty_iff_nonempty.mp emp
    exact (step v vs).1 (ih _ (erase_ssubset vs)).1

omit [DecidableRel G.Adj] in
/-- Cancel independent lists and retain any one bounded mark. The mark may vanish at zero. -/
theorem retainMark (H T K : Finset V) (hTH : T ⊆ H) (hKT : K ⊆ T)
    (ind : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j) (j : V) (hj : j ∈ K)
    (w : ℕ → ℝ) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) :
    (∑ h ∈ states (C := C) G H,
      (∏ u ∈ T, ((available G H h u).card : ℝ)⁻¹) *
      ∏ k ∈ K, w (available G H h k).card) ≤ exteriorMoment G C (H \ T) j w := by
  classical
  let R := H \ T
  have cover : R ∪ T = H := sdiff_union_of_subset hTH
  have kept (h : V → C) : (∏ k ∈ K, w (available G H h k).card) ≤
      w (available G R (restrictState R h) j).card := by
    rw [← mul_prod_erase K _ hj]
    have others : (∏ k ∈ K.erase j, w (available G H h k).card) ≤ 1 :=
      prod_le_one₀ (fun _ _ => h0 _) (fun _ _ => h1 _)
    have localEq := independentAvailable G R T j (hKT hj) ind h
    rw [cover] at localEq
    exact (mul_le_of_le_one_right (h0 _) others).trans_eq (by rw [localEq])
  have bound := independentMarkedDeletion (C := C) G R T disjoint_sdiff_self_left ind
    (fun f => w (available G R f j).card) (fun _ _ => h0 _)
  rw [cover] at bound
  exact (sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (kept h)
    (prod_nonneg (fun _ _ => by positivity)))).trans bound

omit [DecidableRel G.Adj] in
/-- A general mark on the whole list distribution can be inserted in the product bound. -/
theorem productBudget (H U : Finset V) (hUH : U ⊆ H)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (w : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) {l f a b : ℝ}
    (hf : 0 ≤ f) (budget : DeletionBudget G C H U l w f) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ h ∈ states (C := C) G H, ∏ i ∈ U,
      (1 + (1 / ((available G H h i).card : ℝ)) * (a+b*w (available G H h i).card))) ≤
      (number G C H : ℝ) * ((1-f)*(1+(1/l)*a)^U.card + f*(1+(1/l)*(a+b))^U.card) := by
  apply markedProductMixture U _ _ _ ha hb
  intro T sub K incl
  have hi := fun i (h : i ∈ T) j (h' : j ∈ T) => ind i (sub h) j (sub h')
  obtain ⟨ratio, moment⟩ := budget T sub
  rcases K.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simpa [one_div, mul_comm] using (subsetDeletion (C := C) G H T (sub.trans hUH) hi).trans ratio
  · have h := (retainMark G C H T K (sub.trans hUH) incl hi j hj w h0 h1).trans
      ((moment j (incl hj)).trans (mul_le_mul_of_nonneg_left ratio hf))
    simpa [one_div, zero_pow (card_pos.mpr ⟨j,hj⟩).ne', mul_comm, mul_left_comm, mul_assoc] using h

end TriangleFreeTransition.PositiveMark
