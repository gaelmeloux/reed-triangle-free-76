import Mathlib

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Inhabited C]
variable (G : SimpleGraph V)

/-- Off the specified set the value is fixed, so each partial colouring is counted once. -/
def Valid (S : Finset V) (f : V → C) : Prop :=
  (∀ x, x ∉ S → f x = default) ∧
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

noncomputable def states (S : Finset V) : Finset (V → C) := by
  classical exact univ.filter (Valid G S)

@[simp] lemma mem_states {S : Finset V} {f : V → C} : f ∈ states G S ↔ Valid G S f := by
  classical simp [states]

noncomputable def number (C : Type*) [Fintype C] [Inhabited C] (S : Finset V) : ℕ :=
  (states (C := C) G S).card

noncomputable def available (R : Finset V) (f : V → C) (x : V) : Finset C := by
  classical exact univ.filter fun c => ∀ y ∈ R, G.Adj x y → c ≠ f y

@[simp] lemma mem_available {R : Finset V} {f : V → C} {x : V} {c : C} :
    c ∈ available G R f x ↔ ∀ y ∈ R, G.Adj x y → c ≠ f y := by
  classical simp [available]

noncomputable def allowedStates (R U : Finset V) (L : Finset C) : Finset (V → C) := by
  classical exact (states G (R ∪ U)).filter fun f => ∀ x ∈ U, f x ∈ L

/-- Multiply the available list sizes on independent extension vertices and sum
over exterior colourings. Lists of size zero are allowed. -/
theorem extend_independent (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (L : Finset C) :
    (allowedStates G R U L).card = ∑ f ∈ states G R, ∏ x ∈ U, ((available G R f x) ∩ L).card := by
  classical
  let box (f : V → C) := Fintype.piFinset (fun x => if x ∈ U then available G R f x ∩ L else {f x})
  have boxmem (g f : V → C) : g ∈ box f ↔
      (∀ x ∈ U, g x ∈ available G R f x ∩ L) ∧ (∀ x, x ∉ U → g x = f x) := by
    rw [show box f = _ from rfl, Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨fun x hx => by simpa [hx] using h x, fun x hx => by simpa [hx] using h x⟩
    · rintro ⟨h,gf⟩ x
      by_cases hx : x ∈ U
      · simpa only [hx, ↓reduceIte] using h x hx
      · simpa [hx] using gf x hx
  have ru {x : V} (hx : x ∈ R) : x ∉ U := fun hu => disjoint_left.mp apart hx hu
  have parts : allowedStates G R U L = (states G R).biUnion box := by
    ext g
    simp only [allowedStates,mem_filter,mem_states,mem_biUnion,boxmem]
    constructor
    · rintro ⟨good,lists⟩
      let f (x : V) := if x ∈ R then g x else default
      have gf (x) (hx : x ∈ R) : f x = g x := by simp [f,hx]
      refine ⟨f, ⟨fun x hx => by simp [f,hx], ?_⟩, ?_, ?_⟩
      · intro x hx y hy e
        simpa [gf x hx,gf y hy] using good.2 x (mem_union_left _ hx) y (mem_union_left _ hy) e
      · intro x hx
        refine mem_inter.mpr ⟨(mem_available G).mpr ?_, lists x hx⟩
        intro y hy e
        simpa [gf y hy] using good.2 x (mem_union_right _ hx) y (mem_union_left _ hy) e
      · intro x hx
        by_cases hr : x ∈ R
        · exact (gf x hr).symm
        · simpa [f,hr] using good.1 x (by simp [hr,hx])
    · rintro ⟨f, good, hu, away⟩
      refine ⟨⟨?_,?_⟩,fun x hx => (mem_inter.mp (hu x hx)).2⟩
      · intro x hx
        have hr : x ∉ R := fun h => hx (mem_union_left _ h)
        have hU : x ∉ U := fun h => hx (mem_union_right _ h)
        exact (away x hU).trans (good.1 x hr)
      · intro x hx y hy e
        rcases mem_union.mp hx with xr | xu <;> rcases mem_union.mp hy with yr | yu
        · simpa [away x (ru xr),away y (ru yr)] using good.2 x xr y yr e
        · rw [away x (ru xr)]
          exact ((mem_available G).mp (mem_inter.mp (hu y yu)).1 x xr e.symm).symm
        · rw [away y (ru yr)]
          exact (mem_available G).mp (mem_inter.mp (hu x xu)).1 y yr e
        · exact (ind x xu y yu e).elim
  rw [parts,card_biUnion]
  · apply sum_congr rfl
    intro f _
    simp only [box,Fintype.card_piFinset]
    rw [← Finset.prod_subset (s₁ := U) (s₂ := univ) (subset_univ U) (fun x _ hx => by simp [hx])]
    exact prod_congr rfl (fun x hx => by simp [hx])
  · intro f hf g hg neq
    apply disjoint_left.mpr
    intro a af ag
    apply neq
    funext x
    by_cases xu : x ∈ U
    · have xr : x ∉ R := fun h => ru h xu
      rw [((mem_states G).mp hf).1 x xr,((mem_states G).mp hg).1 x xr]
    · exact ((boxmem a f).mp af).2 x xu |>.symm.trans (((boxmem a g).mp ag).2 x xu)

lemma number_union_independent (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) :
    number G C (R ∪ U) = ∑ f ∈ states G R, ∏ x ∈ U, (available (C := C) G R f x).card := by
  classical
  simpa [number,allowedStates] using extend_independent G R U apart ind (univ : Finset C)

private lemma card_available (R U : Finset V) (v : V) (f : V → C)
    (neighbours : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) :
    (available G (R ∪ U) f v).card = ∑ c : C, if (∀ x ∈ U, f x ≠ c) then 1 else 0 := by
  classical
  have eq : available G (R ∪ U) f v = univ.filter (fun c => ∀ x ∈ U, f x ≠ c) := by
    ext c
    simp only [mem_available,mem_filter,mem_univ,true_and]
    constructor
    · intro h x hx
      exact (h x ((neighbours x).mp hx).1 ((neighbours x).mp hx).2).symm
    · intro h x hx e
      exact (h x ((neighbours x).mpr ⟨hx,e⟩)).symm
  rw [eq,Finset.card_filter]

/-- Exact star factorization when the neighbours of the centre are independent. -/
theorem number_star (R U : Finset V) (v : V) (fresh : v ∉ R ∪ U)
    (apart : Disjoint R U) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (neighbours : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) :
    number G C (insert v (R ∪ U)) =
      ∑ f ∈ states G R, ∑ c : C, ∏ x ∈ U, ((available G R f x).erase c).card := by
  classical
  have centre := number_union_independent (C := C) G (R ∪ U) {v}
    (disjoint_singleton_right.mpr fresh) (by simp)
  simp only [union_singleton,prod_singleton] at centre
  rw [centre]
  simp_rw [card_available G R U v _ neighbours]
  rw [sum_comm]
  have per (c : C) : (∑ f ∈ states (C := C) G (R ∪ U), if ∀ x ∈ U, f x ≠ c then 1 else 0) =
      ∑ f ∈ states G R, ∏ x ∈ U, ((available G R f x).erase c).card := by
    have h := extend_independent G R U apart ind (univ.erase c)
    have erase (S : Finset C) : S ∩ univ.erase c = S.erase c := by ext; simp [and_comm]
    simp only [erase] at h
    unfold allowedStates at h
    rw [Finset.card_filter] at h
    simpa only [mem_erase, mem_univ, and_true] using h
  rw [sum_congr rfl (fun c _ => per c),sum_comm]

end TriangleFreeTransition
