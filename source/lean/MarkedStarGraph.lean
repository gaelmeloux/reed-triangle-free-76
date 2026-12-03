import DeletionBound
import MarkedChoices

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Inhabited C]
variable (G : SimpleGraph V)

def restrictState (R : Finset V) (h : V → C) (x : V) : C :=
  if x ∈ R then h x else default

/-- Split the sum of any observable of the exterior and the neighbourhood into
a sum over exterior states followed by independent list assignments. -/
theorem independentObservable {W : Type*} [AddCommMonoid W]
    (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (w : (V → C) → (U → C) → W) :
    (∑ h ∈ states G (R ∪ U), w (restrictState R h) (fun u : U => h u)) =
      ∑ f ∈ states G R, ∑ g ∈ starChoices U (available G R f), w f g := by
  classical
  let glue (f : V → C) (g : U → C) (x : V) := if hx : x ∈ U then g ⟨x,hx⟩ else f x
  let splitState (h : V → C) : Σ _ : V → C, U → C := ⟨restrictState R h,fun u => h u⟩
  have disj (x : V) (hx : x ∈ R) : x ∉ U := fun h => disjoint_left.mp apart hx h
  have split_ok (h : V → C) (hh : h ∈ states G (R ∪ U)) :
      splitState h ∈ (states G R).sigma (fun f => starChoices U (available G R f)) := by
    have val := (mem_states G).mp hh
    apply mem_sigma.mpr
    refine ⟨(mem_states G).mpr ⟨fun x hx => by simp [splitState, restrictState,hx], ?_⟩, ?_⟩
    · intro x hx y hy e
      simpa [splitState,restrictState,hx,hy] using val.2 x (mem_union_left _ hx) y (mem_union_left _ hy) e
    · apply Fintype.mem_piFinset.mpr
      intro x
      apply (mem_available G).mpr
      intro y hy e
      simpa [splitState,restrictState,hy] using val.2 x (mem_union_right _ x.2) y (mem_union_left _ hy) e
  have join_ok (f : V → C) (g : U → C) (hf : f ∈ states G R)
      (hg : g ∈ starChoices U (available G R f)) : glue f g ∈ states G (R ∪ U) := by
    have val := (mem_states G).mp hf
    have lists := Fintype.mem_piFinset.mp hg
    apply (mem_states G).mpr
    constructor
    · intro x hx
      simp only [mem_union,not_or] at hx
      simpa [glue,hx.2] using val.1 x hx.1
    · intro x hx y hy e
      rcases mem_union.mp hx with xr | xu <;> rcases mem_union.mp hy with yr | yu
      · simpa [glue,disj x xr,disj y yr] using val.2 x xr y yr e
      · simpa [glue,disj x xr,yu] using ((mem_available G).mp (lists ⟨y,yu⟩) x xr e.symm).symm
      · simpa [glue,xu,disj y yr] using (mem_available G).mp (lists ⟨x,xu⟩) y yr e
      · exact (ind x xu y yu e).elim
  rw [sum_sigma']
  apply sum_bij' (fun h _ => splitState h) (fun p _ => glue p.1 p.2) split_ok
  · intro p hp
    exact join_ok _ _ (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  · intro h hh
    funext x
    by_cases xu : x ∈ U
    · simp [glue,splitState,xu]
    by_cases xr : x ∈ R
    · simp [glue,splitState,restrictState,xu,xr]
    · simpa [glue,splitState,restrictState,xu,xr] using ((mem_states G).mp hh).1 x (by simp [xr,xu]) |>.symm
  · rintro ⟨f,g⟩ hfg
    have hf := (mem_states G).mp (mem_sigma.mp hfg).1
    have left : restrictState R (glue f g) = f := by
      funext x
      by_cases xr : x ∈ R
      · simp [restrictState,glue,xr,disj x xr]
      · simpa [restrictState,xr] using (hf.1 x xr).symm
    have right : (fun x : U => glue f g x) = g := funext (fun x => by simp [glue,x.2])
    simp [splitState,left,right]
  · intros; rfl

lemma card_starChoices (U : Finset V) (L : V → Finset C) :
    (starChoices U L).card = ∏ u ∈ U, (L u).card := by
  classical
  rw [starChoices,Fintype.card_piFinset]
  exact Finset.prod_coe_sort U (fun u => (L u).card)

/-- Neighbours inside an independent set make no contribution to each other's lists. -/
lemma independentAvailable (R U : Finset V) (u : V) (hu : u ∈ U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (h : V → C) :
    available G (R ∪ U) h u = available G R (restrictState R h) u := by
  ext c
  simp only [mem_available]
  constructor
  · intro ok y hy e
    simpa [restrictState,hy] using ok y (mem_union_left _ hy) e
  · intro ok y hy e
    rcases mem_union.mp hy with yr | yu
    · simpa [restrictState,yr] using ok y yr e
    · exact (ind u hu y yu e).elim

/-- Number of complete states in which a marked vertex has only its present colour available. -/
noncomputable def markedCount (C : Type*) [Fintype C] [DecidableEq C] [Inhabited C] (S : Finset V) (v : V) : ℕ :=
  ∑ f ∈ states (C := C) G S, if (available G S f v).card = 1 then 1 else 0

/-- Exact exterior count for a marked neighbour, including empty lists elsewhere. -/
theorem markedNeighbourCount (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (u : V) (hu : u ∈ U) :
    markedCount G C (R ∪ U) u =
      ∑ f ∈ states (C := C) G R,
        if (available G R f u).card = 1 then ∏ x ∈ U, (available G R f x).card else 0 := by
  classical
  unfold markedCount
  simp_rw [independentAvailable G R U u hu ind]
  refine (independentObservable (C := C) G R U apart ind (fun f _ => if (available G R f u).card = 1 then (1:ℕ) else 0)).trans ?_
  apply sum_congr rfl
  intro f _
  by_cases h : (available G R f u).card = 1 <;> simp [h,card_starChoices]

/-- The joint contribution of independent neighbours for an arbitrary weight on their list sizes. -/
theorem independentListWeight {W : Type*} [CommSemiring W]
    (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (w : (U → ℕ) → W) :
    (∑ h ∈ states (C := C) G (R ∪ U), w (fun x : U => (available G (R ∪ U) h x).card)) =
      ∑ f ∈ states (C := C) G R,
        (∏ x ∈ U, ((available G R f x).card : W)) * w (fun x : U => (available G R f x).card) := by
  classical
  have per (h : V → C) :
      (fun x : U => (available G (R ∪ U) h x).card) =
      (fun x : U => (available G R (restrictState R h) x).card) :=
    funext fun x => congrArg Finset.card (independentAvailable G R U x x.2 ind h)
  simp_rw [per]
  rw [independentObservable (C := C) G R U apart ind (fun f _ => w (fun x : U => (available G R f x).card))]
  simp [card_starChoices,nsmul_eq_mul]



lemma ownColourAvailable (S : Finset V) (h : V → C) (hh : h ∈ states G S) (x : V) (hx : x ∈ S) :
    h x ∈ available G S h x :=
  (mem_available G).mpr (((mem_states G).mp hh).2 x hx)

/-- A locally frozen proper colouring is equivalently a deleted colouring with exactly one extension. -/
theorem markedCount_eq_deleted (S : Finset V) (v : V) (hv : v ∈ S) :
    markedCount G C S v =
      ∑ h ∈ states (C := C) G (S.erase v), if (available G (S.erase v) h v).card = 1 then 1 else 0 := by
  classical
  have eq := markedNeighbourCount (C := C) G (S.erase v) {v} (by simp) (by simp) v (by simp)
  simp only [union_singleton,insert_erase hv,prod_singleton] at eq
  rw [eq]
  apply sum_congr rfl
  intro f _
  by_cases h : (available G (S.erase v) f v).card = 1 <;> simp [h]

lemma rootAvailability (R U : Finset V) (v : V) (h : V → C)
    (nbr : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) :
    (available G (R ∪ U) h v).card = missCount (fun x : U => h x) := by
  classical
  unfold missCount
  apply congrArg Finset.card
  ext c
  simp only [mem_available,mem_sdiff,mem_univ,true_and]
  constructor
  · intro ok hit
    obtain ⟨x,_,hx⟩ := mem_image.mp hit
    exact ok x ((nbr x).mp x.2).1 ((nbr x).mp x.2).2 hx.symm
  · intro absent y hy e eq
    apply absent
    exact mem_image.mpr ⟨⟨y,(nbr y).mpr ⟨hy,e⟩⟩,mem_univ _,eq.symm⟩

/-- Any moment or atom of the number of available root colours may be taken on the list product. -/
theorem rootObservable {W : Type*} [AddCommMonoid W] (R U : Finset V) (v : V)
    (apart : Disjoint R U) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (nbr : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) (w : ℕ → W) :
    (∑ h ∈ states (C := C) G (R ∪ U), w (available G (R ∪ U) h v).card) =
      ∑ f ∈ states G R, ∑ g ∈ starChoices U (available (C := C) G R f), w (missCount g) := by
  classical
  simp_rw [rootAvailability G R U v _ nbr]
  exact independentObservable (C := C) G R U apart ind (fun _ g => w (missCount g))

theorem markedCentreCount (R U : Finset V) (v : V) (fresh : v ∉ R ∪ U)
    (apart : Disjoint R U) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (nbr : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) :
    markedCount G C (insert v (R ∪ U)) v =
      ∑ f ∈ states G R, ((starChoices U (available (C := C) G R f)).filter
        (fun g => missCount g = 1)).card := by
  classical
  rw [markedCount_eq_deleted G _ v (mem_insert_self ..),erase_insert fresh]
  simpa only [card_filter] using rootObservable (C := C) G R U v apart ind nbr
    (fun n => if n = 1 then (1:ℕ) else 0)

/-- Simultaneously delete any independent set, carrying any nonnegative mark on
the exterior. Empty lists can discard exterior states, which yields an inequality. -/
theorem independentMarkedDeletion (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (F : (V → C) → ℝ) (pos : ∀ f ∈ states G R, 0 ≤ F f) :
    (∑ h ∈ states G (R ∪ U),
      (∏ u ∈ U, ((available G (R ∪ U) h u).card : ℝ)⁻¹) * F (restrictState R h)) ≤
    ∑ f ∈ states G R, F f := by
  classical
  have per (h : V → C) :
      (∏ u ∈ U, ((available G (R ∪ U) h u).card : ℝ)⁻¹) =
      (∏ u ∈ U, ((available G R (restrictState R h) u).card : ℝ)⁻¹) :=
    prod_congr rfl (fun u hu => by rw [independentAvailable G R U u hu ind])
  simp_rw [per]
  rw [independentObservable (C := C) G R U apart ind
    (fun f _ => (∏ u ∈ U, ((available G R f u).card : ℝ)⁻¹) * F f)]
  apply sum_le_sum
  intro f hf
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod,prod_inv_distrib,← mul_assoc]
  by_cases z : (∏ u ∈ U, ((available G R f u).card : ℝ)) = 0
  · simpa [z] using pos f hf
  · simp [z]



/-- Higher joint reciprocal-list moments. One marked factor survives deletion
and each other marked factor is bounded using the colour presently at its site. -/
theorem independentMixedDeletion (R U : Finset V) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (K : Finset V) (sub : K ⊆ U) (j : V) (hj : j ∈ K) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (∑ h ∈ states (C := C) G (R ∪ U),
      (∏ u ∈ U, ((available G (R ∪ U) h u).card : ℝ)⁻¹) *
      ∏ k ∈ K, x^(available G (R ∪ U) h k).card) ≤
    x^(K.card-1) * ∑ f ∈ states (C := C) G R, x^(available G R f j).card := by
  classical
  have weight (h : V → C) (hh : h ∈ states G (R ∪ U)) :
      (∏ k ∈ K, x^(available G (R ∪ U) h k).card) ≤
      x^(K.card-1) * x^(available G R (restrictState R h) j).card := by
    have keep (k : V) (hk : k ∈ K.erase j) : x^(available G (R ∪ U) h k).card ≤ x := by
      have pos := card_pos.mpr (show (available G (R ∪ U) h k).Nonempty from
        ⟨h k,ownColourAvailable G _ h hh k (mem_union_right _ (sub (mem_of_mem_erase hk)))⟩)
      simpa only [pow_one] using pow_le_pow_of_le_one x0 x1 pos
    have prodBound := Finset.prod_le_prod₀ (fun k (_ : k ∈ K.erase j) => pow_nonneg x0 _) keep
    rw [← mul_prod_erase K (fun k => x^(available G (R ∪ U) h k).card) hj]
    simp only [prod_const,card_erase_of_mem hj] at prodBound
    rw [independentAvailable G R U j (sub hj) ind]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left prodBound (pow_nonneg x0 (available G R (restrictState R h) j).card)
  have step := sum_le_sum (s := states (C := C) G (R ∪ U)) (fun h hh =>
    mul_le_mul_of_nonneg_left (weight h hh)
      (prod_nonneg (s := U) (f := fun u => ((available G (R ∪ U) h u).card : ℝ)⁻¹) (fun _ _ => by positivity)))
  rw [mul_sum]
  exact step.trans (independentMarkedDeletion G R U apart ind
    (fun f => x^(K.card-1) * x^(available G R f j).card)
    (fun _ _ => mul_nonneg (pow_nonneg x0 _) (pow_nonneg x0 _)))

/-- Any linear inequality among five list-product counts lifts to the same inequality
among graph counts. The two marked counts detect a single available colour at the
centre and each neighbour, respectively. Coefficients may have either sign. -/
theorem liftMarkedStarLaw [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (S : Finset V) (v : V) (hv : v ∈ S) (A B T J M : ℝ)
    (law : ∀ L : V → Finset C, let U := neighboursOn G S v
      A*(∑ c : C, ∏ u ∈ U, (((L u).erase c).card : ℝ)) +
      B*(∏ u ∈ U, ((L u).card : ℝ)) +
      T*((starChoices U L).filter (fun g => missCount g = 1)).card ≤
      J*(∑ j ∈ U, ∏ u ∈ U.erase j, ((L u).card : ℝ)) +
      M*((U.filter fun u => (L u).card = 1).card : ℝ)*(∏ u ∈ U, ((L u).card : ℝ))) :
    A*(number G C S : ℝ) + B*number G C (S.erase v) + T*markedCount G C S v ≤
      J*(∑ j ∈ neighboursOn G S v, (number G C ((S.erase v).erase j) : ℝ)) +
      M*(∑ j ∈ neighboursOn G S v, (markedCount G C (S.erase v) j : ℝ)) := by
  classical
  let U := neighboursOn G S v
  let R := (S.erase v) \ U
  let L (f : V → C) := available G R f
  have sub : U ⊆ S.erase v := by
    intro x hx
    obtain ⟨xs,adj⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(G.ne_of_adj adj).symm,xs⟩
  have apart : Disjoint R U := disjoint_sdiff_self_left
  have ind (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ¬ G.Adj x y := by
    intro e
    exact tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)
  have cover : R ∪ U = S.erase v := sdiff_union_of_subset sub
  have fresh : v ∉ R ∪ U := by simp [cover]
  have ns (x) : x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x := by
    rw [cover]; constructor
    · exact fun hx => ⟨sub hx,(mem_filter.mp hx).2⟩
    · exact fun h => mem_filter.mpr ⟨mem_of_mem_erase h.1,h.2⟩
  have ins : insert v (R ∪ U) = S := by rw [cover,insert_erase hv]
  have zv : (number G C S : ℝ) =
      ∑ f ∈ states G R, ∑ c : C, ∏ x ∈ U, (((L f x).erase c).card : ℝ) := by
    have eq := number_star (C := C) G R U v fresh apart ind ns
    rw [ins] at eq; exact_mod_cast eq
  have base : (number G C (S.erase v) : ℝ) =
      ∑ f ∈ states G R, ∏ x ∈ U, ((L f x).card : ℝ) := by
    have eq := number_union_independent (C := C) G R U apart ind
    rw [cover] at eq; exact_mod_cast eq
  have atom : (markedCount G C S v : ℝ) = ∑ f ∈ states G R,
      (((starChoices U (L f)).filter (fun g => missCount g = 1)).card : ℝ) := by
    have eq := markedCentreCount (C := C) G R U v fresh apart ind ns
    rw [ins] at eq; exact_mod_cast eq
  have del (j) (hj : j ∈ U) : (number G C ((S.erase v).erase j) : ℝ) =
      ∑ f ∈ states G R, ∏ x ∈ U.erase j, ((L f x).card : ℝ) := by
    have er : R ∪ U.erase j = (S.erase v).erase j := by
      rw [← cover]
      ext x; simp only [mem_union,mem_erase]
      have jr : j ∉ R := fun h => disjoint_left.mp apart h hj
      grind
    have eq := number_union_independent (C := C) G R (U.erase j) (apart.mono_right (erase_subset ..))
      (fun x hx y hy => ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    rw [er] at eq; exact_mod_cast eq
  have mark (j) (hj : j ∈ U) : (markedCount G C (S.erase v) j : ℝ) =
      ∑ f ∈ states G R, if (L f j).card = 1 then ∏ x ∈ U, ((L f x).card : ℝ) else 0 := by
    have eq := markedNeighbourCount (C := C) G R U apart ind j hj
    rw [cover] at eq; exact_mod_cast eq
  have singles (f : V → C) :
      ((U.filter fun u => (L f u).card = 1).card : ℝ)*(∏ u ∈ U, ((L f u).card : ℝ)) =
        ∑ j ∈ U, if (L f j).card = 1 then ∏ u ∈ U, ((L f u).card : ℝ) else 0 := by
    rw [← sum_filter]; simp [nsmul_eq_mul]
  have each (f : V → C) := law (L f)
  change _ ≤ J*(∑ j ∈ U, _) + M*(∑ j ∈ U, _)
  rw [zv,base,atom,sum_congr rfl del,sum_congr rfl mark]
  rw [sum_comm (s := U) (t := states (C := C) G R),sum_comm (s := U) (t := states (C := C) G R)]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro f _
  have h := each f
  dsimp only at h
  rw [mul_assoc, singles f] at h
  simpa only [mul_sum,← sum_add_distrib,U] using h

/-- Joint reciprocal-list bound for any independent subset of a coloured graph. -/
theorem subsetDeletion (H T : Finset V) (sub : T ⊆ H)
    (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    (∑ h ∈ states (C := C) G H,
      ∏ u ∈ T, ((available G H h u).card : ℝ)⁻¹) ≤ (number G C (H \ T) : ℝ) := by
  classical
  have h := independentMarkedDeletion (C := C) G (H \ T) T disjoint_sdiff_self_left ind
    (fun _ => 1) (by simp)
  simpa [sdiff_union_of_subset sub,number] using h

/-- A chosen Laplace mark survives deletion of an arbitrary independent subset. -/
theorem subsetMixedDeletion (H T : Finset V) (hTH : T ⊆ H)
    (ind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b)
    (K : Finset V) (sub : K ⊆ T) (j : V) (hj : j ∈ K) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (∑ h ∈ states (C := C) G H,
      (∏ u ∈ T, ((available G H h u).card : ℝ)⁻¹) * ∏ k ∈ K, x^(available G H h k).card) ≤
    x^(K.card-1) * ∑ f ∈ states (C := C) G (H \ T), x^(available G (H \ T) f j).card := by
  classical
  simpa only [sdiff_union_of_subset hTH] using independentMixedDeletion (C := C) G
    (H \ T) T disjoint_sdiff_self_left ind K sub j hj x0 x1

end TriangleFreeTransition
