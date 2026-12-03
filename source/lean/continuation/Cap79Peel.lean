import Cap79Prefix

namespace TriangleFreeTransition.Cap79Peel
open Finset Cap79Suffix Cap79Prefix
variable {I : Type*} [DecidableEq I] {q : ℕ}

private def extend (W : Finset I) (i : I) (a : Fin q) (f : W → Fin q) : ↥(insert i W) → Fin q :=
  fun z => if e : z.val = i then a else f ⟨z.val,(mem_insert.mp z.property).resolve_left e⟩

private def restrict (W : Finset I) (i : I) (h : ↥(insert i W) → Fin q) : W → Fin q :=
  fun z => h ⟨z.val,mem_insert_of_mem z.property⟩

private theorem missingExtend (W : Finset I) (i : I) (hi : i ∉ W) (a : Fin q) (f : W → Fin q) :
    missCount (extend W i a f) = ((univ \ univ.image f).erase a).card := by
  apply congrArg Finset.card
  ext c
  simp only [mem_sdiff,mem_univ,true_and,mem_image,Subtype.exists,mem_erase]
  constructor
  · intro h
    refine ⟨fun e => h ?_,fun ex => h ?_⟩
    · exact ⟨i,mem_insert_self ..,by simp [extend,e]⟩
    · obtain ⟨j,hj,eq⟩ := ex
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      exact ⟨j,mem_insert_of_mem hj,by simpa [extend,ne] using eq⟩
  · rintro ⟨ne,abs⟩ ⟨j,hj,eq⟩
    by_cases e : j = i
    · exact ne (by simpa [extend,e] using eq.symm)
    · have hj' := (mem_insert.mp hj).resolve_left e
      exact abs ⟨j,hj',by simpa [extend,e] using eq⟩

/-- A selected last row can be replaced by one count-dependent upper operator. -/
theorem peelOne (W : Finset I) (i : I) (hi : i ∉ W) (L : I → Finset (Fin q))
    (s : ℕ) (hs : 0 < s) (low : s ≤ (L i).card) {F : ℕ → ℝ} (anti : Antitone F) :
    (∑ h ∈ starChoices (insert i W) L, F (missCount h)) ≤
      ((L i).card:ℝ)*(∑ f ∈ starChoices W L, step s F (missCount f)) := by
  classical
  let J := starChoices (insert i W) L
  let rows := (starChoices W L) ×ˢ L i
  have exactSum : (∑ h ∈ J, F (missCount h)) =
      ∑ x ∈ rows, F (((univ \ univ.image x.1).erase x.2).card) := by
    refine sum_bij' (fun h _ => (restrict W i h,h ⟨i,mem_insert_self ..⟩))
      (fun z _ => extend W i z.2 z.1) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      have av := Fintype.mem_piFinset.mp hh
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => av ⟨j,mem_insert_of_mem j.property⟩),av _⟩
    · rintro ⟨f,a⟩ hz
      obtain ⟨hf,ha⟩ := mem_product.mp hz
      apply Fintype.mem_piFinset.mpr
      rintro ⟨j,hj⟩
      by_cases e : j = i
      · simpa [extend,e] using ha
      · simpa [extend,e] using Fintype.mem_piFinset.mp hf ⟨j,(mem_insert.mp hj).resolve_left e⟩
    · intro h _
      funext j
      obtain ⟨j,hj⟩ := j
      by_cases e : j = i <;> simp [extend,restrict,e]
    · rintro ⟨f,a⟩ _
      apply Prod.ext
      · funext j
        obtain ⟨j,hj⟩ := j
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simp [extend,restrict,ne]
      · simp [extend]
    · intro h _
      have eq : extend W i (h ⟨i,mem_insert_self ..⟩) (restrict W i h) = h := by
        funext j
        obtain ⟨j,hj⟩ := j
        by_cases e : j = i <;> simp [extend,restrict,e]
      rw [←missingExtend _ _ hi _,eq]
  change (∑ h ∈ J, F (missCount h)) ≤ _
  rw [exactSum,show rows = _ ×ˢ _ by rfl,sum_product,mul_sum]
  apply sum_le_sum
  intro f _
  have h := rowBound s hs (L i) (univ \ univ.image f) low anti
  exact (div_le_iff₀ (by exact_mod_cast hs.trans_le low : 0 < ((L i).card:ℝ))).mp h |>.trans_eq (mul_comm ..)

/-- Erase any chosen suffix before evaluating the remaining prefix. -/
theorem peel (W S : Finset I) (L : I → Finset (Fin q)) (s : ℕ) (hs : 0 < s)
    (apart : Disjoint W S) (sizes : ∀ i ∈ S, s ≤ (L i).card) {F : ℕ → ℝ} (anti : Antitone F) :
    (∑ h ∈ starChoices (S ∪ W) L, F (missCount h)) ≤
      (∏ i ∈ S, ((L i).card:ℝ)) * (∑ h ∈ starChoices W L, ((step s)^[S.card] F) (missCount h)) := by
  classical
  induction S using Finset.induction generalizing F with
  | empty =>
    let obs (B : Finset I) := ∑ f ∈ starChoices B L, F (missCount f)
    simp only [card_empty,Function.iterate_zero,Function.id_def,prod_empty,one_mul]
    change obs (∅ ∪ W) ≤ obs W
    rw [empty_union]
  | insert i S fresh ih =>
    have notW : i ∉ W := fun hi => Finset.disjoint_left.mp apart hi (mem_insert_self ..)
    have d : Disjoint W S := apart.mono_right (subset_insert ..)
    have low := sizes i (mem_insert_self ..)
    have rest (j) (hj : j ∈ S) := sizes j (mem_insert_of_mem hj)
    rw [insert_union,card_insert_of_notMem fresh,prod_insert fresh,Function.iterate_succ_apply]
    have start := peelOne (S ∪ W) i (by simp [fresh,notW]) L s hs low anti
    have finish := ih d rest (stepAntitone s anti)
    exact start.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left finish (Nat.cast_nonneg (L i).card))

end TriangleFreeTransition.Cap79Peel
