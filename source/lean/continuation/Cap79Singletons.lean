import PositiveListLaw
import UpperGraphFit

namespace TriangleFreeTransition.Cap79Singletons
open Finset UpperCount

variable {I : Type*} [DecidableEq I] {q : ℕ}

/-- Colours untouched by singleton rows. Repeated singletons only increase the available count. -/
def singles (W : Finset I) (L : I → Finset (Fin q)) := W.filter (fun i => (L i).card = 1)

omit [DecidableEq I] in
private theorem activeExists (W : Finset I) (L : I → Finset (Fin q)) :
    ∃ K : Finset (Fin q), K.card = q - (singles W L).card ∧
      ∀ i ∈ singles W L, ∀ c ∈ K, c ∉ L i := by
  let S := singles W L
  let D := S.biUnion L
  have bd : D.card ≤ S.card := by
    calc D.card ≤ ∑ i ∈ S, (L i).card := card_biUnion_le
         _ = ∑ _i ∈ S, 1 := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
         _ = S.card := by simp
  have hs : q - S.card ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨K,hK,eq⟩ := exists_subset_card_eq hs
  exact ⟨K, eq, fun i hi c hc hL => (mem_sdiff.mp (hK hc)).2 (mem_biUnion.mpr ⟨i,hi,hL⟩)⟩

/-- Lower bound from one common product across all colours spared by the singleton rows. -/
theorem survivingProduct (W : Finset I) (L : I → Finset (Fin q))
    (pos : ∀ i ∈ W, 0 < (L i).card) :
    ((q - (singles W L).card : ℕ) : ℝ) *
      (∏ i ∈ W \ singles W L, (((L i).card:ℝ)-1)/(L i).card) ≤
      ∑ c, ∏ i ∈ W, avoidCoupon (L i) c := by
  obtain ⟨K,hK,away⟩ := activeExists W L
  have cmp (c : Fin q) (hc : c ∈ K) :
      (∏ i ∈ W \ singles W L, (((L i).card:ℝ)-1)/(L i).card) ≤
        ∏ i ∈ W, avoidCoupon (L i) c := by
    have sub : singles W L ⊆ W := filter_subset _ _
    rw [←prod_sdiff (f:=fun i => avoidCoupon (L i) c) sub]
    have forced : (∏ i ∈ singles W L, avoidCoupon (L i) c) = 1 := by
      apply prod_eq_one
      intro i hi
      have ne : ((L i).card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i (sub hi)).ne'
      simp [avoidCoupon,erase_eq_of_notMem (away i hi c hc),ne]
    rw [forced,mul_one]
    apply prod_le_prod₀
    · intro i hi
      have hp : (1:ℝ) ≤ (L i).card := by exact_mod_cast pos i (mem_sdiff.mp hi).1
      exact div_nonneg (by linarith) (by positivity)
    · intro i hi
      have hp := pos i (mem_sdiff.mp hi).1
      by_cases h : c ∈ L i
      · simp [avoidCoupon,card_erase_of_mem h,Nat.cast_sub (by omega : 1 ≤ (L i).card)]
      · unfold avoidCoupon
        rw [erase_eq_of_notMem h]
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have lower := sum_le_sum cmp
  have upper := sum_le_sum_of_subset_of_nonneg (s:=K) (t:=univ) (f:=fun c => ∏ i ∈ W, avoidCoupon (L i) c)
    (subset_univ K) (fun c _ _ => prod_nonneg (fun i _ => by unfold avoidCoupon; positivity))
  simpa [hK,nsmul_eq_mul] using lower.trans upper

private noncomputable def coord (t : ℝ) (L : Finset (Fin q)) (c : Fin q) : ℝ :=
  if c ∈ L then (1+charge t L.card/L.card)/L.card else 0

/-- The charged tangent restricted to any colours untouched by all singleton lists.
Each row pays only for incidences with this set. -/
theorem restrictedTangent (W : Finset I) (L : I → Finset (Fin q))
    (pos : ∀ i ∈ W, 0 < (L i).card) (K : Finset (Fin q))
    (away : ∀ i ∈ singles W L, ∀ c ∈ K, c ∉ L i) (t : ℝ) :
    (1+t)*K.card - ∑ i ∈ W \ singles W L,
      ((K ∩ L i).card:ℝ)*((1+charge t (L i).card/(L i).card)/(L i).card) ≤
      Real.exp t*(∑ c, ∏ i ∈ W, avoidCoupon (L i) c) := by
  have avoid0 (c : Fin q) (i : I) : 0 ≤ avoidCoupon (L i) c := by unfold avoidCoupon; positivity
  have one (c) (hc : c ∈ K) :
      1+t-(∑ i ∈ W, coord t (L i) c) ≤ Real.exp t*(∏ i ∈ W, avoidCoupon (L i) c) := by
    have per (i) (hi : i ∈ W) : Real.exp (-coord t (L i) c) ≤ avoidCoupon (L i) c := by
      have hp := pos i hi
      by_cases h : c ∈ L i
      · have h2 : 2 ≤ (L i).card := by
          by_contra! sm
          exact away i (mem_filter.mpr ⟨hi,by omega⟩) c hc h
        simpa [coord,h,avoidCoupon,card_erase_of_mem h,Nat.cast_sub (by omega : 1 ≤ (L i).card)] using
          chargeSurvival t (L i).card h2
      · simp [coord,h,avoidCoupon,Nat.cast_ne_zero.mpr hp.ne']
    have hprod := prod_le_prod₀ (fun i (_ : i ∈ W) => (Real.exp_pos (-coord t (L i) c)).le) per
    rw [←Real.exp_sum,sum_neg_distrib] at hprod
    calc 1+t-(∑ i ∈ W, coord t (L i) c) ≤ Real.exp (t-(∑ i ∈ W, coord t (L i) c)) := by
           linarith only [Real.add_one_le_exp (t-(∑ i ∈ W, coord t (L i) c))]
         _ = Real.exp t * Real.exp (-(∑ i ∈ W, coord t (L i) c)) := by rw [sub_eq_add_neg,Real.exp_add]
         _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
  have row (i) : (∑ c ∈ K, coord t (L i) c) =
      ((K ∩ L i).card:ℝ)*((1+charge t (L i).card/(L i).card)/(L i).card) := by
    classical
    simp [coord,nsmul_eq_mul]
  have nonzero : (∑ i ∈ W, ∑ c ∈ K, coord t (L i) c) =
      ∑ i ∈ W \ singles W L, ∑ c ∈ K, coord t (L i) c := by
    refine (sum_subset (sdiff_subset : W \ singles W L ⊆ W) ?_).symm
    intro i hi hn
    have hsi : i ∈ singles W L := by simpa [hi] using hn
    exact sum_eq_zero (fun c hc => by simp [coord,away i hsi c hc])
  have h := sum_le_sum one
  rw [sum_sub_distrib,sum_comm,nonzero,←mul_sum] at h
  simp_rw [row] at h
  have upper := sum_le_sum_of_subset_of_nonneg (s:=K) (t:=univ) (f:=fun c => ∏ i ∈ W, avoidCoupon (L i) c)
    (subset_univ K) (fun c _ _ => prod_nonneg (fun i _ => avoid0 c i))
  simp only [sum_const,nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left upper (Real.exp_pos t).le]

/-- The singleton-sensitive effective degree in the coupon tangent.
The right-hand statistic is the actual conditional coupon mean. -/
theorem effectiveDegreeTangent (W : Finset I) (L : I → Finset (Fin q))
    (pos : ∀ i ∈ W, 0 < (L i).card) (hm : (singles W L).card ≤ q)
    (t g : ℝ) (ht : 0 ≤ t) (fit : ∀ i ∈ W, charge t (L i).card ≤ g+(t-g)*w (L i).card) :
    let m : ℝ := (singles W L).card
    let r := ∑ i ∈ W, 1/((L i).card:ℝ)
    let u := ∑ i ∈ W, w (L i).card/((L i).card:ℝ)
    (1+t)*q-(m+(q-m)*(r-m))-g*r-(t-g)*u ≤ Real.exp t*(∑ c, ∏ i ∈ W, avoidCoupon (L i) c) := by
  obtain ⟨K,hK,away⟩ := activeExists W L
  let S := singles W L
  have sub : S ⊆ W := filter_subset _ _
  have hK' : (K.card:ℝ) = (q:ℝ) - S.card := by rw [hK,Nat.cast_sub hm]
  have rows (i) (hi : i ∈ W \ S) :
      ((K ∩ L i).card:ℝ)*((1+charge t (L i).card/(L i).card)/(L i).card) ≤
      ((K.card:ℝ)+g)*(1/((L i).card:ℝ))+(t-g)*(w (L i).card/((L i).card:ℝ)) := by
    have hW := (mem_sdiff.mp hi).1
    have s0 : 0 < ((L i).card:ℝ) := by exact_mod_cast pos i hW
    have bk : ((K ∩ L i).card:ℝ) ≤ K.card := by exact_mod_cast card_le_card inter_subset_left
    have bs : ((K ∩ L i).card:ℝ) ≤ (L i).card := by exact_mod_cast card_le_card inter_subset_right
    have ch := chargeNonneg ht (pos i hW)
    have p1 := mul_le_mul_of_nonneg_right bk s0.le
    have p2 := mul_le_mul_of_nonneg_right bs ch
    have p3 := mul_le_mul_of_nonneg_right (fit i hW) s0.le
    field_simp
    nlinarith only [p1,p2,p3]
  have s1 : ∑ i ∈ S, 1/((L i).card:ℝ) = (S.card:ℝ) := by
    calc ∑ i ∈ S, 1/((L i).card:ℝ) = ∑ _i ∈ S, (1:ℝ) := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]; norm_num)
         _ = _ := by simp
  have s2 : ∑ i ∈ S, w (L i).card/((L i).card:ℝ) = (S.card:ℝ) := by
    calc ∑ i ∈ S, w (L i).card/((L i).card:ℝ) = ∑ _i ∈ S, (1:ℝ) := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]; norm_num [w])
         _ = _ := by simp
  have sr := sum_sdiff (f:=fun i => 1/((L i).card:ℝ)) sub
  have su := sum_sdiff (f:=fun i => w (L i).card/((L i).card:ℝ)) sub
  rw [s1] at sr
  rw [s2] at su
  have total := sum_le_sum rows
  rw [sum_add_distrib,←mul_sum,←mul_sum] at total
  have cost := restrictedTangent W L pos K away t
  change (1+t)*q-((S.card:ℝ)+_)-_-_ ≤ _
  rw [←sr,←su,←hK']
  change (1+t)*K.card - _ ≤ _ at cost
  simp only [S] at total hK' ⊢
  nlinarith only [cost,total,hK',congrArg (fun x : ℝ => t*x) hK']

end TriangleFreeTransition.Cap79Singletons
