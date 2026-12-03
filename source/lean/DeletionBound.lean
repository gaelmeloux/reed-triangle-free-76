import StarCount
import CountingKernel

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def neighboursOn (S : Finset V) (v : V) := S.filter (G.Adj v)

lemma neighboursOn_le_degree (S : Finset V) (v : V) :
    (neighboursOn G S v).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card (fun x hx => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2)

variable (C : Type*) [Fintype C] [DecidableEq C] [Inhabited C]

/-- Two-deletion lower bound for counts of ordinary proper colourings. -/
theorem twoDeletion (tri : G.CliqueFree 3) (S : Finset V) (v : V) (hv : v ∈ S)
    {t : ℝ} (ht : 2 ≤ t) :
    ((1+t) * Fintype.card C - (neighboursOn G S v).card) * (number G C (S.erase v) : ℝ) ≤
    Real.exp t * number G C S +
      t * ∑ u ∈ neighboursOn G S v, (number G C ((S.erase v).erase u) : ℝ) := by
  classical
  let U := neighboursOn G S v
  let R := (S.erase v) \ U
  have sub : U ⊆ S.erase v := by
    intro x hx
    obtain ⟨xs,adj⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(G.ne_of_adj adj).symm,xs⟩
  have apart : Disjoint R U := disjoint_sdiff_self_left
  have ind (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ¬ G.Adj x y := by
    intro e
    exact tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)
  have cover : R ∪ U = S.erase v := sdiff_union_of_subset sub
  have ns (x) : x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x := by
    rw [cover]; constructor
    · exact fun hx => ⟨sub hx,(mem_filter.mp hx).2⟩
    · exact fun h => mem_filter.mpr ⟨mem_of_mem_erase h.1,h.2⟩
  have ins : insert v (R ∪ U) = S := by rw [cover,insert_erase hv]
  let L (f : V → C) := available G R f
  have zv : (number G C S : ℝ) =
      ∑ f ∈ states G R, ∑ c : C, ∏ x ∈ U, (((L f x).erase c).card : ℝ) := by
    have eq := number_star (C := C) G R U v (by simp [cover]) apart ind ns
    rw [ins] at eq
    exact_mod_cast eq
  have base : (number G C (S.erase v) : ℝ) =
      ∑ f ∈ states G R, ∏ x ∈ U, ((L f x).card : ℝ) := by
    have eq := number_union_independent (C := C) G R U apart ind
    rw [cover] at eq
    exact_mod_cast eq
  have del (j) (hj : j ∈ U) : (number G C ((S.erase v).erase j) : ℝ) =
      ∑ f ∈ states G R, ∏ x ∈ U.erase j, ((L f x).card : ℝ) := by
    have er : R ∪ U.erase j = (S.erase v).erase j := by
      rw [← cover]
      ext x
      simp only [mem_union,mem_erase]
      have jr : j ∉ R := fun h => disjoint_left.mp apart h hj
      grind
    have eq := number_union_independent (C := C) G R (U.erase j) (apart.mono_right (erase_subset ..))
      (fun x hx y hy => ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    rw [er] at eq
    exact_mod_cast eq
  change ((1+t)*Fintype.card C-U.card) * _ ≤ _ + t * ∑ j ∈ U, _
  rw [base,zv,sum_congr rfl del]
  have all := sum_le_sum (s := states (C := C) G R) (fun f _ => starProductBound U (L f) ht)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at all
  exact all.trans_eq (by rw [sum_comm (s := states (C := C) G R) (t := U)])

private lemma deletionStep (tri : G.CliqueFree 3) (S : Finset V) (v : V) (hv : v ∈ S)
    {t l : ℝ} (ht : 2 ≤ t) (hl : 0 < l)
    (recBound : ∀ u ∈ neighboursOn G S v, l * number G C ((S.erase v).erase u) ≤ number G C (S.erase v)) :
    ((1+t)*Fintype.card C - (neighboursOn G S v).card * (1+t/l)) *
      number G C (S.erase v) ≤ Real.exp t * number G C S := by
  have each (u) (hu : u ∈ neighboursOn G S v) :
      (number G C ((S.erase v).erase u) : ℝ) ≤ number G C (S.erase v) / l :=
    (le_div_iff₀ hl).mpr (by simpa [mul_comm] using recBound u hu)
  have budget := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at budget
  have used := mul_le_mul_of_nonneg_left budget (show 0 ≤ t by linarith)
  have h := twoDeletion G C tri S v hv ht
  linarith only [used,h,show (neighboursOn G S v).card * (1+t/l) * number G C (S.erase v) =
    (neighboursOn G S v).card * number G C (S.erase v) +
      t * ((neighboursOn G S v).card * (number G C (S.erase v) / l)) by ring]

/-- A uniform fixed-palette criterion. Neighbours of a deleted centre have degree at
most D-1 in the smaller graph. Only positivity is needed for a full-degree centre. -/
theorem colourCountCriterion (tri : G.CliqueFree 3) (D : ℕ) (cap : ∀ u, G.degree u ≤ D)
    {t l : ℝ} (ht : 2 ≤ t) (hl : 0 < l)
    (growth : Real.exp t * l ≤ (1+t)*Fintype.card C - (D-1 : ℝ)*(1+t/l))
    (last : 0 < (1+t)*Fintype.card C - (D : ℝ)*(1+t/l)) :
    ∀ S : Finset V, 0 < number G C S ∧
      ∀ v ∈ S, (neighboursOn G S v).card < D →
        l * number G C (S.erase v) ≤ number G C S := by
  classical
  intro S
  revert S
  refine Finset.strongInduction ?_
  intro S ih
  have coeff : 0 ≤ 1+t/l := add_nonneg zero_le_one (div_nonneg (by linarith) hl.le)
  have step (v) (vs : v ∈ S) :
      ((1+t)*Fintype.card C - (neighboursOn G S v).card * (1+t/l)) * number G C (S.erase v) ≤
        Real.exp t * number G C S := by
    apply deletionStep G C tri S v vs ht hl
    intro u hu
    have uv : G.Adj u v := ((mem_filter.mp hu).2 : G.Adj v u).symm
    have adjv : v ∈ neighboursOn G S u := mem_filter.mpr ⟨vs,uv⟩
    have remove : neighboursOn G (S.erase v) u = (neighboursOn G S u).erase v := by
      ext x; simp [neighboursOn,and_assoc]
    have less := card_lt_card (erase_ssubset adjv)
    rw [← remove] at less
    exact (ih _ (erase_ssubset vs)).2 u (mem_erase.mpr ⟨G.ne_of_adj uv,(mem_filter.mp hu).1⟩)
      (lt_of_lt_of_le less ((neighboursOn_le_degree G S u).trans (cap u)))
  constructor
  · by_cases emp : S = ∅
    · subst S
      change 0 < (states (C := C) G ∅).card
      apply card_pos.mpr
      exact ⟨fun _ => default,(mem_states G).mpr ⟨by simp,by simp⟩⟩
    obtain ⟨v,vs⟩ := ne_empty_iff_nonempty.mp emp
    have smaller : (0 : ℝ) < number G C (S.erase v) := Nat.cast_pos.mpr (ih _ (erase_ssubset vs)).1
    have d : ((neighboursOn G S v).card : ℝ) ≤ D :=
      by exact_mod_cast (neighboursOn_le_degree G S v).trans (cap v)
    have pos := lt_of_lt_of_le last (sub_le_sub_left (mul_le_mul_of_nonneg_right d coeff) _)
    have r := lt_of_lt_of_le (mul_pos pos smaller) (step v vs)
    exact Nat.cast_pos.mp (pos_of_mul_pos_right r (Real.exp_pos _).le)
  · intro v vs low
    have d : ((neighboursOn G S v).card : ℝ) ≤ (D:ℝ)-1 := by
      have h : ((neighboursOn G S v).card : ℝ) + 1 ≤ D := by exact_mod_cast low
      linarith
    have bound := growth.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right d coeff) _)
    have chain := (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (number G C (S.erase v)) : (0:ℝ) ≤ _)).trans (step v vs)
    rw [mul_assoc] at chain
    exact le_of_mul_le_mul_left chain (Real.exp_pos _)

end TriangleFreeTransition
