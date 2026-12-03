import Cap77SingletonLarge
import Cap77AdversaryPositive

namespace TriangleFreeTransition.Cap77ErasureMean

open Finset Cap77SingletonLarge Cap77MarkedMiss Cap77AdversaryPositive

noncomputable section

variable {I : Type*} [DecidableEq I]

def binaryRows (U : Finset I) (L : I → Finset (Fin 40)) : Finset I :=
  U.filter fun i => (L i).card = 2

def wideRows (U : Finset I) (L : I → Finset (Fin 40)) : Finset I :=
  U \ (singletonRows U L ∪ binaryRows U L)

def forcedLabels (U : Finset I) (L : I → Finset (Fin 40)) : Finset (Fin 40) :=
  (singletonRows U L).biUnion L

private theorem imageRemaining (c : Fin 40) (A : Finset (Fin 40)) :
    (remainingRow c A).image c.succAbove = A.erase c := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨c.succAbove_ne y,(mem_filter.mp hy).2⟩
  · intro hx
    obtain ⟨hne,hin⟩ := mem_erase.mp hx
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hne
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hin⟩,rfl⟩

private theorem cardRemaining (c : Fin 40) (A : Finset (Fin 40)) :
    (remainingRow c A).card = (A.erase c).card := by
  rw [←imageRemaining,card_image_of_injective _ c.succAbove_right_injective]

def retention (s : ℕ) : ℝ := ((s-1:ℕ):ℝ)/(s:ℝ)

private theorem retentionBounds (s : ℕ) :
    0 ≤ retention s ∧ retention s ≤ 1 :=
  ⟨by unfold retention; positivity,
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le s 1) (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 0 in
private theorem worstErasure (s j : ℕ) (lo : 3 ≤ s) (hi : s ≤ 40) :
    retention (s-1)^min j (s-1) ≤ retention s^min j s := by
  by_cases cut : j ≤ s-1
  · rw [min_eq_left cut,min_eq_left (by omega : j ≤ s)]
    apply pow_le_pow_left₀ (retentionBounds _).1
    unfold retention
    have hs : (0:ℝ) < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hpre : (0:ℝ) < ((s-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < s-1)
    rw [div_le_div_iff₀ hpre hs, Nat.cast_pred (by omega : 0 < s-1),
      Nat.cast_pred (by omega : 0 < s)]
    nlinarith only
  · rw [min_eq_right (by omega : s-1 ≤ j),min_eq_right (by omega : s ≤ j)]
    interval_cases s <;> norm_num [retention]

omit [DecidableEq I] in
private theorem noForcedErase (U : Finset I) (L : I → Finset (Fin 40)) {c : Fin 40}
    (hc : c ∈ eligible U L) (i : I) (hi : i ∈ singletonRows U L) : c ∉ L i := by
  obtain ⟨iu,is⟩ := mem_filter.mp hi
  intro hit
  have one := card_erase_add_one hit
  have nz := card_pos.mpr ((mem_filter.mp hc).2 i iu)
  omega

omit [DecidableEq I] in
/-- A colour is eligible to be missed exactly when no singleton row forces it. -/
theorem eligibleExact (U : Finset I) (L : I → Finset (Fin 40))
    (pos : ∀ i ∈ U, (L i).Nonempty) : eligible U L = univ \ forcedLabels U L := by
  ext c
  constructor
  · intro hc
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro hf
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hf
    exact noForcedErase U L hc i hi hit
  · intro hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    by_cases hit : c ∈ L i
    · by_contra miss
      have ez := not_nonempty_iff_eq_empty.mp miss
      have sz := card_erase_add_one hit
      rw [ez,card_empty,zero_add] at sz
      have hf : c ∈ forcedLabels U L := mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,sz.symm⟩,hit⟩
      exact (mem_sdiff.mp hc).2 hf
    · rw [erase_eq_of_notMem hit]
      exact pos i hi

omit [DecidableEq I] in
private theorem forcedCardAfter (U : Finset I) (L : I → Finset (Fin 40)) {c : Fin 40}
    (hc : c ∈ eligible U L) :
    ((singletonRows U L).biUnion fun i => remainingRow c (L i)).card = (forcedLabels U L).card := by
  classical
  let S := (singletonRows U L).biUnion fun i => remainingRow c (L i)
  have heq : S.image c.succAbove = forcedLabels U L := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      have he : x ∈ (L i).erase c := mem_erase.mpr
        ⟨fun h => noForcedErase U L hc i hi (h ▸ hx), hx⟩
      rw [←imageRemaining] at he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨i,hi,hy⟩,rfl⟩
  rw [←heq,card_image_of_injective _ c.succAbove_right_injective]

/-- Every originally nonsingleton row of width at least three has the same
erasure charge whether it contains the marked colour or avoids it. After
excluding forced peers, precisely the untouched binary rows are charged. -/
theorem conditionalMean (U : Finset I) (L : I → Finset (Fin 40)) {c : Fin 40}
    (hc : c ∈ eligible U L) (j : ℕ)
    (hj : j ≤ 39 - ((forcedLabels U L).card + Cap77Narrow.incidence (binaryRows U L) L c))
    (p : ℝ) (hp : 0 ≤ p)
    (power : p^j ≤ (1/2:ℝ)^(min j 2*((binaryRows U L).card - Cap77Narrow.incidence (binaryRows U L) L c)) *
      ∏ i ∈ wideRows U L, retention ((L i).card-1)^min j ((L i).card-1)) :
    ∃ K : Finset (Fin 39), K.card = j ∧
      (K.card:ℝ)*p ≤ ∑ a ∈ K, ∏ i ∈ U, avoidCoupon (remainingRow c (L i)) a := by
  classical
  let S := singletonRows U L
  let B := binaryRows U L
  let D := B.filter fun i => c ∈ L i
  let R (i : I) := remainingRow c (L i)
  let A := S.biUnion R ∪ D.biUnion R
  have Ssub : S ⊆ U := filter_subset _ _
  have Bsub : B ⊆ U := filter_subset _ _
  have Dsub : D ⊆ B := filter_subset _ _
  have disj : Disjoint S B := by
    apply disjoint_left.mpr
    intro i hi he
    have oi : (L i).card = 1 := (mem_filter.mp hi).2
    have ti : (L i).card = 2 := (mem_filter.mp he).2
    omega
  have Dwidth (i : I) (hi : i ∈ D) : (R i).card = 1 := by
    have oi := card_erase_add_one (mem_filter.mp hi).2
    have ti : (L i).card = 2 := (mem_filter.mp (Dsub hi)).2
    rw [cardRemaining]
    omega
  have DA : (D.biUnion R).card ≤ D.card := by
    exact card_biUnion_le.trans (by rw [sum_congr rfl Dwidth]; simp)
  have Acard : A.card ≤ (forcedLabels U L).card + D.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add (forcedCardAfter U L hc).le DA)
  obtain ⟨K,hK,kCard⟩ := exists_subset_card_eq (n := j) (s := (univ : Finset (Fin 39)) \ A)
    (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      change j ≤ 39-((forcedLabels U L).card+D.card) at hj
      omega)
  have Rpos (i : I) (hi : i ∈ U) : (R i).Nonempty := by
    apply card_pos.mp
    rw [cardRemaining]
    exact card_pos.mpr ((mem_filter.mp hc).2 i hi)
  refine ⟨K,kCard,subsetMean U R K p Rpos hp ?_⟩
  rw [kCard]
  refine power.trans ?_
  unfold rowProduct
  let f (i : I) := retention (R i).card^((K ∩ R i).card)
  change _ ≤ ∏ i ∈ U, f i
  have forced (i : I) (hi : i ∈ S ∪ D) : f i = 1 := by
    have outside : K ∩ R i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ak,ar⟩ := mem_inter.mp ha
      apply (mem_sdiff.mp (hK ak)).2
      rcases mem_union.mp hi with hs | hd
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hs,ar⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hd,ar⟩)
    simp [f,outside]
  have binary (i : I) (hi : i ∈ B \ D) : (1/2:ℝ)^min j 2 ≤ f i := by
    have t : (L i).card = 2 := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have e : c ∉ L i := fun hit => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hit⟩)
    have w : (R i).card = 2 := by rw [cardRemaining,erase_eq_of_notMem e,t]
    have k : (K ∩ R i).card ≤ min j 2 := by
      apply le_min
      · exact (card_le_card inter_subset_left).trans kCard.le
      · exact (card_le_card inter_subset_right).trans w.le
    have fval : f i = (1/2:ℝ)^((K ∩ R i).card) := by
      simp only [f,w,retention]
      norm_num
    rw [fval]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) k
  have win (i : I) (hi : i ∈ wideRows U L) :
      retention ((L i).card-1)^min j ((L i).card-1) ≤ f i := by
    have iu : i ∈ U := (mem_sdiff.mp hi).1
    let s := (L i).card
    have sp : 0 < s := (card_pos.mpr (Rpos i iu)).trans_le
      (by rw [cardRemaining]; exact card_le_card (erase_subset _ _))
    have no₁ : s ≠ 1 := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨iu,h⟩))
    have no₂ : s ≠ 2 := fun h => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨iu,h⟩))
    have slo : 3 ≤ s := by omega
    have shi : s ≤ 40 := by simpa [s] using card_le_univ (L i)
    have mid : retention (s-1)^min j (s-1) ≤ retention (R i).card^min j (R i).card := by
      by_cases hit : c ∈ L i
      · rw [cardRemaining,card_erase_of_mem hit]
      · rw [cardRemaining,erase_eq_of_notMem hit]
        exact worstErasure s j slo shi
    apply mid.trans
    exact pow_le_pow_of_le_one (retentionBounds _).1 (retentionBounds _).2
      (le_min ((card_le_card inter_subset_left).trans kCard.le) (card_le_card inter_subset_right))
  have sub₁ : S ∪ B ⊆ U := union_subset Ssub Bsub
  have sub₂ : S ∪ D ⊆ S ∪ B := union_subset_union (fun _ h => h) Dsub
  have diff : (S ∪ B) \ (S ∪ D) = B \ D := by
    ext i
    constructor
    · intro hi
      obtain ⟨h,hh⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨?_,fun h => hh (mem_union_right _ h)⟩
      exact (mem_union.mp h).resolve_left (fun hs => hh (mem_union_left _ hs))
    · intro hi
      obtain ⟨h,hh⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_union_right _ h,fun hs =>
        (mem_union.mp hs).elim (fun hit => disjoint_left.mp disj hit h) hh⟩
  rw [←prod_sdiff (f:=f) sub₁,←prod_sdiff (f:=f) sub₂,diff,prod_congr rfl forced,prod_const_one,mul_one]
  have wideProd := prod_le_prod₀
    (fun i (_ : i ∈ wideRows U L) => pow_nonneg (retentionBounds ((L i).card-1)).1 _) win
  have binaryProd := prod_le_prod₀ (fun _ (_ : _ ∈ B \ D) => pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _) binary
  rw [prod_const,←pow_mul,card_sdiff_of_subset Dsub] at binaryProd
  rw [mul_comm]
  exact mul_le_mul wideProd binaryProd (pow_nonneg (by norm_num) _)
    (prod_nonneg fun _ _ => pow_nonneg (retentionBounds _).1 _)

/-- A direct miss-mean cutoff and the conditional incidence charges suffice
on actual fillings. The chart provides geometric power bounds and the
binomial inequalities for each eligible marked colour. -/
theorem conditionalPayment (U : Finset I) (L : I → Finset (Fin 40))
    (pos : ∀ i ∈ U, (L i).Nonempty)
    (target p₀ alpha delta : ℝ) (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (ha : 0 ≤ alpha) (hd : 0 ≤ delta)
    (direct : Cap79Prefix.binomial (eligible U L).card p₀ UpperCount.phi ≤ target)
    (fee : ((eligible U L).card:ℝ)*p₀*alpha+2*((binaryRows U L).card:ℝ)*delta ≤ target)
    (localBound : ∀ c ∈ eligible U L, ∃ (j : ℕ) (p : ℝ),
      j ≤ 39 - ((forcedLabels U L).card + Cap77Narrow.incidence (binaryRows U L) L c) ∧
      (0 ≤ p ∧ p ≤ 1) ∧
      p^j ≤ (1/2:ℝ)^(min j 2*((binaryRows U L).card - Cap77Narrow.incidence (binaryRows U L) L c)) *
        (∏ i ∈ wideRows U L, retention ((L i).card-1)^min j ((L i).card-1)) ∧
      (1/2:ℝ)^Cap77Narrow.incidence (binaryRows U L) L c *
        max (Cap79Prefix.binomial j p (share UpperCount.w)-alpha) 0 ≤
          (Cap77Narrow.incidence (binaryRows U L) L c:ℝ)*delta) :
    Cap77RebalancedGraph.Pays U L target := by
  classical
  let S := eligible U L
  let B := binaryRows U L
  let A := ∑ c ∈ S, miss U L c
  let M := ∏ i ∈ U, ((L i).card:ℝ)
  have m0 : 0 ≤ M := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have sub : B ⊆ U := filter_subset _ _
  have bw (i : I) (hi : i ∈ B) : (L i).card = 2 := (mem_filter.mp hi).2
  have cap (c : Fin 40) := Cap77AdversaryPositive.binaryCap U B sub L pos bw c
  by_cases large : (S.card:ℝ)*p₀ ≤ A
  · have cmp := Cap79Prefix.prefixBound U L S p₀ hp₀ UpperCount.phi
      Cap77ZeroFibre.phiAntitone UpperCount.phiConvex large
    unfold Cap77RebalancedGraph.Pays
    exact (sum_le_sum fun g _ => UpperCount.wLePhi (missCount g)).trans
      (cmp.trans (mul_le_mul_of_nonneg_left direct m0))
  · have localChoice (c : Fin 40) :
        ∃ (K : Finset (Fin 39)) (p : ℝ), (0 ≤ p ∧ p ≤ 1) ∧
          (K.card:ℝ)*p ≤ ∑ a ∈ K, ∏ i ∈ U, avoidCoupon (remainingRow c (L i)) a ∧
          (c ∈ S → (1/2:ℝ)^Cap77Narrow.incidence B L c *
            max (Cap79Prefix.binomial K.card p (share UpperCount.w)-alpha) 0 ≤
              (Cap77Narrow.incidence B L c:ℝ)*delta) := by
      by_cases hc : c ∈ S
      · obtain ⟨j,p,hj,hp,power,excess⟩ := localBound c hc
        obtain ⟨K,kc,mean⟩ := conditionalMean U L hc j hj p hp.1 power
        exact ⟨K,p,hp,mean,fun _ => by rwa [kc]⟩
      · exact ⟨∅,0,⟨le_rfl,zero_le_one⟩,by simp,fun eq => (hc eq).elim⟩
    choose K p hp hmean hexcess using localChoice
    let F (c : Fin 40) := Cap79Prefix.binomial (K c).card (p c) (share UpperCount.w)
    have mzero (c : Fin 40) (hc : c ∉ S) : miss U L c = 0 := by
      simp only [S,eligible,mem_filter,mem_univ,true_and,not_forall] at hc
      obtain ⟨i,hi,he⟩ := hc
      unfold miss
      apply prod_eq_zero hi
      simp [avoidCoupon,not_nonempty_iff_eq_empty.mp he]
    have eq (c : Fin 40) : (∏ i ∈ U, (((L i).erase c).card:ℝ)) = M*miss U L c :=
      eraseMass U L c pos
    have cmp := markedBinomial U L UpperCount.w (by rfl) inheritedShape.1 inheritedShape.2 K p hp hmean
    change _ ≤ ∑ c : Fin 40, (∏ i ∈ U, (((L i).erase c).card:ℝ))*F c at cmp
    simp_rw [eq,mul_assoc,←mul_sum] at cmp
    have restrict : (∑ c : Fin 40, miss U L c*F c) = ∑ c ∈ S, miss U L c*F c :=
      (sum_subset (subset_univ S) (fun c _ hc => by rw [mzero c hc,zero_mul])).symm
    rw [restrict] at cmp
    have rowFee (c : Fin 40) (hc : c ∈ S) :
        miss U L c*F c ≤ miss U L c*alpha+(Cap77Narrow.incidence B L c:ℝ)*delta := by
      have n : 0 ≤ miss U L c := prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        _ = miss U L c*alpha+miss U L c*(F c-alpha) := by ring
        _ ≤ miss U L c*alpha+miss U L c*max (F c-alpha) 0 :=
          add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left ..) n) _
        _ ≤ miss U L c*alpha+(1/2:ℝ)^Cap77Narrow.incidence B L c*max (F c-alpha) 0 :=
          add_le_add_right (mul_le_mul_of_nonneg_right (cap c) (le_max_right ..)) _
        _ ≤ _ := add_le_add_right (hexcess c hc) _
    have incident : (∑ c ∈ S, (Cap77Narrow.incidence B L c:ℝ)) ≤ 2*(B.card:ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun c _ _ => Nat.cast_nonneg _).trans_eq ?_
      exact_mod_cast Cap77Narrow.incidenceSum B L bw
    have below : A ≤ (S.card:ℝ)*p₀ := le_of_lt (lt_of_not_ge large)
    have marked : (∑ c ∈ S, miss U L c*F c) ≤ target := by
      calc
        _ ≤ ∑ c ∈ S, (miss U L c*alpha+(Cap77Narrow.incidence B L c:ℝ)*delta) :=
          sum_le_sum rowFee
        _ = A*alpha+(∑ c ∈ S, (Cap77Narrow.incidence B L c:ℝ))*delta := by
          rw [sum_add_distrib,←sum_mul,←sum_mul]
        _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right below ha)
          (mul_le_mul_of_nonneg_right incident hd)).trans fee
    unfold Cap77RebalancedGraph.Pays
    exact cmp.trans (mul_le_mul_of_nonneg_left marked m0)

end
end TriangleFreeTransition.Cap77ErasureMean
