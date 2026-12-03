import Cap77PositiveLow

namespace TriangleFreeTransition.Cap77PositiveLow64

open Finset UpperCount PairStar TripleStar
open Cap77RebalancedGraph Cap77SingletonLarge

-- Reuse the checks from the preceding singleton theorem.
open private scale priceTick bernstein bernsteinSound tracked widthCostLe payment from Cap77PositiveLow
open private atLeastUnit from Cap77SingletonLarge

private abbrev markNumerator (n a : ℕ) : ℕ := bernstein n a

private def degrees (m : ℕ) : ℕ := if 2 ≤ m ∧ m ≤ 22 then 65 else 64

private def costTick (m i : ℕ) : ℕ :=
  2000 * (degrees m - m) + 773 * min (2 * (i+1)) (degrees m-m)

private def baseDen (n : ℕ) : ℕ := 2000*128*n

private def probTick (n C : ℕ) : ℕ :=
  scale * (baseDen n-C)^128 / (baseDen n)^128

private def boostedTick (m i : ℕ) : ℕ :=
  10000*priceTick m i +
    if m = 1 then 3815694 * (6*i-2*(degrees m-m)) else 0

private def cell (m i : ℕ) : Bool :=
  let n := 40-m
  let a := probTick n (costTick m i)
  decide (a ≤ scale) &&
  (decide (10^10 ≤ boostedTick m i) ||
   decide (10000*markNumerator n a ≤ boostedTick m i * scale^n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table :
    (List.range 24).all (fun k => (List.range ((degrees (k+1)-(k+1))/2+1)).all (cell (k+1))) = true := by
  decide +kernel

private theorem cellFacts {m i : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 24)
    (hi : i ≤ (degrees m-m)/2) :
    probTick (40-m) (costTick m i) ≤ scale ∧
    (10^10 ≤ boostedTick m i ∨
      10000*markNumerator (40-m) (probTick (40-m) (costTick m i)) ≤
        boostedTick m i * scale^(40-m)) := by
  have h := List.all_eq_true.mp table (m-1) (List.mem_range.mpr (by omega))
  rw [show m-1+1=m by omega] at h
  have h' := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simpa only [cell,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using h'

set_option maxRecDepth 8192 in
private theorem probabilitySound {n C : ℕ} (hn : 0 < n) (cb : C ≤ baseDen n) :
    (probTick n C:ℝ)/scale ≤ Real.exp (-(C:ℝ)/(2000*(n:ℝ))) := by
  let D : ℝ := baseDen n
  let c : ℝ := C
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have Dform : D = 2000*128*(n:ℝ) := by norm_num [D,baseDen]
  have hD : 0 < D := by rw [Dform]; positivity
  have hc : c ≤ D := by dsimp [c,D]; exact_mod_cast cb
  have pol : ((probTick n C:ℝ)/scale) ≤ (1-c/D)^128 := by
    have floor : probTick n C * (baseDen n)^128 ≤ scale*(baseDen n-C)^128 :=
      Nat.div_mul_le_self _ _
    have castFloor : (probTick n C:ℝ)*D^128 ≤ (scale:ℝ)*(D-c)^128 := by
      dsimp only [D,c]
      exact_mod_cast floor
    apply (div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).mpr
    have divExpr : 1-c/D = (D-c)/D := by rw [sub_div,div_self hD.ne']
    rw [divExpr,div_pow,div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hD _)).mpr (by simpa only [mul_comm] using castFloor)
  refine pol.trans ?_
  have step : 1-c/D ≤ Real.exp (-c/D) := by
    rw [neg_div]
    simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(c/D))
  have powered := pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ hc hD.le)) step 128
  rw [←Real.exp_natCast_mul] at powered
  have arg : (128:ℝ)*(-c/D) = -(C:ℝ)/(2000*(n:ℝ)) := by
    rw [Dform]
    dsimp [c]
    field_simp [hn'.ne']
  change (1-c/D)^128 ≤ Real.exp ((128:ℝ)*(-c/D)) at powered
  rwa [arg] at powered

variable {I : Type*} [DecidableEq I]

set_option maxHeartbeats 1000000 in
private theorem payments {U : Finset I} {L : I → Finset (Fin 40)} (i : ℕ)
    (positive : ∀ j ∈ U, 0 < (L j).card)
    (cap : U.card ≤ degrees (singletonRows U L).card)
    (lo : (i:ℝ) ≤ ∑ j ∈ U \ singletonRows U L, 1/((L j).card:ℝ)) :
    (boostedTick (singletonRows U L).card i:ℝ)/10^10 ≤
      Cap77NarrowBudget.price U (fun j => (L j).card) 0.0725 0.0057 := by
  classical
  let B := singletonRows U L
  let m := B.card
  change U.card ≤ degrees m at cap
  by_cases one : m = 1
  · let R := U \ B
    let C := R.filter fun j => (L j).card = 2
    let s (j : I) := (L j).card
    let y (j : I) := w (s j)/(s j:ℝ)
    have sub : B ⊆ U := filter_subset _ _
    have cardR : R.card ≤ degrees m-m := by
      rw [show R.card = U.card-m from card_sdiff_of_subset sub]
      omega
    obtain ⟨j,single⟩ := card_eq_one.mp one
    have hj : j ∈ B := by rw [single]; simp
    have ys : y j = 1 := by simp [y,s,(mem_filter.mp hj).2,w]
    have ny (k : I) : 0 ≤ y k := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
    have half (k : I) (hk : k ∈ R) : 1/(s k:ℝ) ≤ 1/3 + if k ∈ C then 1/6 else 0 := by
      by_cases h : k ∈ C
      · have hb := (mem_filter.mp h).2
        norm_num [h,s,hb]
      · have pos : 0 < s k := positive k (mem_sdiff.mp hk).1
        have notOne : s k ≠ 1 := fun e => (mem_sdiff.mp hk).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,e⟩)
        have notTwo : s k ≠ 2 := fun e => h (mem_filter.mpr ⟨hk,e⟩)
        have wide : 3 ≤ s k := by omega
        simpa [h] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3)
          (show (3:ℝ) ≤ s k by exact_mod_cast wide)
    have sum := sum_le_sum half
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)] at sum
    simp only [sum_const,nsmul_eq_mul] at sum
    have binary : 6*i-2*(degrees m-m) ≤ C.card := by
      have count : (6*i:ℕ) ≤ 2*(degrees m-m)+C.card := by
        exact_mod_cast (show 6*(i:ℝ) ≤ 2*((degrees m-m:ℕ):ℝ)+(C.card:ℝ) by
          linarith only [lo,sum,show (R.card:ℝ) ≤ ((degrees m-m:ℕ):ℝ) by exact_mod_cast cardR])
      omega
    have first : 1+0.066942*(C.card:ℝ) ≤ Cap77NarrowBudget.first U s := by
      have subsetC : C ⊆ R := filter_subset _ _
      have value : (∑ k ∈ C, y k) = (C.card:ℝ)*0.066942 := by
        rw [sum_congr rfl (fun k (hk : k ∈ C) =>
          show y k = (0.066942:ℝ) by norm_num [y,s,(mem_filter.mp hk).2,w])]
        simp
      have rest := sum_le_sum_of_subset_of_nonneg subsetC fun k _ _ => ny k
      rw [value] at rest
      change _ ≤ ∑ k ∈ U, y k
      have yb : (∑ k ∈ B, y k) = 1 := by rw [single,sum_singleton,ys]
      rw [←sum_sdiff (f:=y) sub,yb]
      linarith only [rest]
    have pair : (i:ℝ) ≤ pairs U w s := by
      rw [pairs_eq_nested]
      change _ ≤ ∑ a ∈ U, ∑ k ∈ U.erase a, y a/(s k:ℝ)
      have onePair : (i:ℝ) ≤ ∑ k ∈ U.erase j, y j/(s k:ℝ) := by
        rw [ys]
        change (i:ℝ) ≤ ∑ k ∈ U \ B, 1/(s k:ℝ) at lo
        rw [single] at lo
        simpa [s,sdiff_singleton_eq_erase] using lo
      have subset : ({j}:Finset I) ⊆ U := singleton_subset_iff.mpr (sub hj)
      have rest := sum_le_sum_of_subset_of_nonneg
        (f := fun a => ∑ k ∈ U.erase a, y a/(s k:ℝ)) subset (fun a _ _ =>
          sum_nonneg (fun k _ => div_nonneg (ny a) (Nat.cast_nonneg _)))
      exact onePair.trans (by simpa only [sum_singleton] using rest)
    have triple : 0 ≤ triples U w s := by
      unfold triples
      exact sum_nonneg fun a _ => sum_nonneg fun k _ => sum_nonneg fun l _ =>
        div_nonneg (div_nonneg (ny a) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have bc : ((6*i-2*(degrees m-m):ℕ):ℝ) ≤ C.card := Nat.cast_le.mpr binary
    change (boostedTick m i:ℝ)/10^10 ≤ Cap77NarrowBudget.price U s 0.0725 0.0057
    unfold boostedTick Cap77NarrowBudget.price
    rw [ite_eq_left one]
    have old : (priceTick m i:ℝ) = 78200 + 1237*i := by
      rw [one]
      norm_num [priceTick]
    push_cast
    rw [old]
    linarith only [first,pair,triple,bc]
  · change (boostedTick m i:ℝ)/10^10 ≤ _
    have old := payment U L i lo
    change (priceTick m i:ℝ)/1000000 ≤ _ at old
    unfold boostedTick
    rw [ite_eq_right one,add_zero]
    push_cast
    linarith only [old]

private theorem loadBounds (U : Finset I) (L : I → Finset (Fin 40)) (K : Finset (Fin 40))
    (positive : ∀ j ∈ U, 0 < (L j).card) :
    let R := U \ singletonRows U L
    let r : ℝ := ∑ j ∈ R, 1/((L j).card:ℝ)
    let load := ∑ j ∈ R, ((min (L j).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L j).card
    0 ≤ r ∧ r ≤ (R.card:ℝ)/2 ∧ load ≤ R.card+0.773*r ∧ load ≤ (K.card+0.773)*r := by
  dsimp only
  let R := U \ singletonRows U L
  have valid (j : I) (hj : j ∈ R) : 2 ≤ (L j).card := by
    obtain ⟨hm,hns⟩ := mem_sdiff.mp hj
    have hp := positive j hm
    have ne : (L j).card ≠ 1 := fun e => hns (mem_filter.mpr ⟨hm,e⟩)
    omega
  have one (j : I) (hj : j ∈ R) : 1/((L j).card:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast valid j hj)
  have st := sum_le_sum one
  simp only [sum_const,nsmul_eq_mul] at st
  have row (j : I) (hj : j ∈ R) :
      let s := ((L j).card:ℝ)
      let n := (K.card:ℝ)
      let a := ((min (L j).card K.card:ℕ):ℝ)
      let l := Cap79Mean.logCost (L j).card
      a*l ≤ 1+0.773*(1/s) ∧ a*l ≤ (n+0.773)*(1/s) := by
    dsimp only
    let s := ((L j).card:ℝ)
    let n := (K.card:ℝ)
    let a := ((min (L j).card K.card:ℕ):ℝ)
    let l := Cap79Mean.logCost (L j).card
    have s₂ : (2:ℝ) ≤ s := by dsimp [s]; exact_mod_cast valid j hj
    have sp : 0 < s := by linarith only [s₂]
    have lp : 0 ≤ l := by
      unfold l Cap79Mean.logCost
      apply Real.log_nonneg
      exact (one_le_div₀ (by linarith)).mpr (by linarith)
    have leS : a ≤ s := by dsimp [a,s]; exact_mod_cast min_le_left (L j).card K.card
    have leN : a ≤ n := by dsimp [a,n]; exact_mod_cast min_le_right (L j).card K.card
    have width := widthCostLe (valid j hj) (by simpa using card_le_card (subset_univ (L j)))
    change s*l ≤ 1+0.773/s at width
    change a*l ≤ 1+0.773*(1/s) ∧ a*l ≤ (n+0.773)*(1/s)
    constructor
    · simp only [mul_one_div]
      exact (mul_le_mul_of_nonneg_right leS lp).trans width
    · rw [mul_one_div,le_div_iff₀ sp]
      have h := mul_le_mul_of_nonneg_left width (show 0 ≤ a by positivity)
      have frac := (div_le_one sp).mpr leS
      have b := mul_le_mul_of_nonneg_left frac (by norm_num : (0:ℝ) ≤ 0.773)
      calc
        a*l*s = a*(s*l) := by ring
        _ ≤ a*(1+0.773/s) := h
        _ = a+0.773*(a/s) := by ring
        _ ≤ n+0.773 := by linarith only [b,leN]
  refine ⟨sum_nonneg (fun _ _ => by positivity),by linarith only [st],?_,?_⟩
  · have total := sum_le_sum fun j hj => (row j hj).1
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum] using total
  · simpa only [←mul_sum] using sum_le_sum (fun j (hj : j ∈ R) => (row j hj).2)

private theorem payFromProbability (U : Finset I) (L : I → Finset (Fin 40))
    (K : Finset (Fin 40)) (p z : ℝ)
    (positive : ∀ j ∈ U, 0 < (L j).card) (hn : 0 < K.card)
    (away : ∀ j ∈ singletonRows U L, Disjoint K (L j))
    (hp : 0 ≤ p ∧ p ≤ 1)
    (hcost : p ≤ Real.exp (-(∑ j ∈ U \ singletonRows U L,
      ((min (L j).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L j).card)/(K.card:ℝ)))
    (money : Cap79Prefix.binomial K.card p phi ≤ z) : Pays U L z := by
  have hp' : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
  have mean := Cap79Mean.meanOn U L K positive
    (fun j hj a ha => (disjoint_left.mp (away j hj)) ha) hn
  have means := (mul_le_mul_of_nonneg_left hcost hp').trans mean
  have raw := Cap79Prefix.prefixBound U L K p hp phi Cap77ZeroFibre.phiAntitone phiConvex means
  unfold Pays
  exact (sum_le_sum (fun f _ => wLePhi (missCount f))).trans
    (raw.trans (mul_le_mul_of_nonneg_left money (prod_nonneg fun _ _ => Nat.cast_nonneg _)))

/-- The extra binary first payment is used only when there is exactly one singleton.
The chart covers all its singleton counts through 64 and counts 2–22 through 65. -/
theorem rawMiddle65Selected (U : Finset I) (L : I → Finset (Fin 40))
    (cap : U.card ≤ if 2 ≤ (singletonRows U L).card ∧ (singletonRows U L).card ≤ 22
      then 65 else 64)
    (positive : ∀ j ∈ U, 0 < (L j).card)
    (hm : 1 ≤ (singletonRows U L).card) (hm' : (singletonRows U L).card ≤ 24) :
    Pays U L (Cap77NarrowBudget.price U (fun j => (L j).card) 0.0725 0.0057) := by
  let B := singletonRows U L
  let m := B.card
  change 1 ≤ m at hm
  change m ≤ 24 at hm'
  change U.card ≤ degrees m at cap
  let R := U \ B
  let r : ℝ := ∑ j ∈ R, 1/((L j).card:ℝ)
  let n := 40-m
  have cardR : R.card ≤ degrees m-m := by
    rw [show R.card = U.card-m from card_sdiff_of_subset (filter_subset _ _)]
    omega
  obtain ⟨K,hK,away⟩ := tracked U L
  change K.card = n at hK
  have nNat : 7 ≤ n := by dsimp [n]; omega
  have hn : 0 < K.card := by rw [hK]; omega
  have hn' : 0 < (K.card:ℝ) := by exact_mod_cast hn
  let load := ∑ j ∈ R, ((min (L j).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L j).card
  have bounds : 0 ≤ r ∧ r ≤ (R.card:ℝ)/2 ∧ load ≤ R.card+0.773*r ∧
      load ≤ (K.card+0.773)*r := loadBounds U L K positive
  have top : r ≤ ((degrees m-m:ℕ):ℝ)/2 :=
    bounds.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast cardR) (by norm_num))
  let i := ⌊r⌋₊
  have lo : (i:ℝ) ≤ r := Nat.floor_le bounds.1
  have fit : i ≤ (degrees m-m)/2 := by
    have mul : 2*(i:ℝ) ≤ ((degrees m-m:ℕ):ℝ) := by linarith only [lo,top]
    have nat : 2*i ≤ degrees m-m := by exact_mod_cast mul
    omega
  have hi : 2*r ≤ ((min (2*(i+1)) (degrees m-m):ℕ):ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · have h := Nat.lt_floor_add_one r
      push_cast
      linarith only [h]
    · linarith only [top]
  have cv : load ≤ (costTick m i:ℝ)/2000 := by
    unfold costTick
    push_cast at hi ⊢
    linarith only [hi,bounds.2.2.1,show (R.card:ℝ) ≤ ((degrees m-m:ℕ):ℝ) by exact_mod_cast cardR]
  obtain ⟨range,good⟩ := cellFacts hm hm' fit
  have pay := payments i positive cap lo
  change (boostedTick m i:ℝ)/10^10 ≤ _ at pay
  rcases good with unit | good
  · apply atLeastUnit
    apply le_trans _ pay
    have cast : (10^10:ℝ) ≤ boostedTick m i := by exact_mod_cast unit
    linarith only [cast]
  let a := probTick n (costTick m i)
  let p := (a:ℝ)/scale
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    refine ⟨by dsimp [p]; positivity,?_⟩
    exact (div_le_one (by norm_num [scale])).mpr (by exact_mod_cast range)
  have bd : costTick m i ≤ baseDen n := by
    have h : degrees m ≤ 65 := by unfold degrees; split <;> omega
    have order := min_le_right (2*(i+1)) (degrees m-m)
    unfold costTick baseDen
    dsimp [n]
    omega
  have proof := probabilitySound (show 0 < n by omega) bd
  change p ≤ Real.exp (-(costTick m i:ℝ)/(2000*(n:ℝ))) at proof
  rw [←hK] at proof
  have hcost : p ≤ Real.exp (-load/(K.card:ℝ)) := by
    apply proof.trans (Real.exp_le_exp.mpr ?_)
    rw [show -(costTick m i:ℝ)/(2000*(K.card:ℝ)) =
      (-(costTick m i:ℝ)/2000)/(K.card:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [cv]) hn'.le
  apply payFromProbability U L K p _ positive hn away hp hcost
  apply le_trans _ pay
  rw [hK,←bernsteinSound nNat range]
  have ds : 0 < (scale:ℝ)^n := pow_pos (by norm_num [scale]) _
  apply (div_le_iff₀ (by positivity)).mpr
  have cast : (10000:ℝ)*(markNumerator n a:ℝ) ≤ (boostedTick m i:ℝ)*(scale:ℝ)^n := by
    exact_mod_cast good
  linarith only [cast]

private theorem twentyFourCell :
    probTick 16 67092 ≤ scale ∧ markNumerator 16 (probTick 16 67092) ≤ priceTick 24 0 * scale^16 := by
  decide +kernel

/-- With 24 singleton rows the low list price holds at any degree. Small reciprocal
sums use the projected log charge, while large reciprocal sums pay the unit mark. -/
theorem rawTwentyFour (U : Finset I) (L : I → Finset (Fin 40))
    (positive : ∀ j ∈ U, 0 < (L j).card) (hm : (singletonRows U L).card = 24) :
    Pays U L (Cap77NarrowBudget.price U (fun j => (L j).card) 0.0725 0.0057) := by
  let R := U \ singletonRows U L
  let r : ℝ := ∑ j ∈ R, 1/((L j).card:ℝ)
  by_cases large : 2 ≤ r
  · apply atLeastUnit
    have pay := payment U L 2 large
    rw [hm] at pay
    norm_num [priceTick] at pay
    linarith only [pay]
  obtain ⟨K,hK,away⟩ := tracked U L
  rw [hm] at hK
  norm_num at hK
  let load := ∑ j ∈ R, ((min (L j).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L j).card
  have bound : load ≤ (K.card+0.773)*r := (loadBounds U L K positive).2.2.2
  rw [hK] at bound
  let p := (probTick 16 67092:ℝ)/scale
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    refine ⟨by dsimp [p]; positivity,?_⟩
    exact (div_le_one (by norm_num [scale])).mpr (by exact_mod_cast twentyFourCell.1)
  have hcost : p ≤ Real.exp (-load/(K.card:ℝ)) := by
    rw [hK]
    apply (probabilitySound (n:=16) (C:=67092) (by decide)
      (by norm_num [baseDen])).trans
    apply Real.exp_le_exp.mpr
    norm_num at bound ⊢
    linarith only [bound,lt_of_not_ge large]
  apply payFromProbability U L K p _ positive (by rw [hK]; decide) away hp hcost
  have pay := payment U L 0 (show (0:ℝ) ≤ r from sum_nonneg fun _ _ => by positivity)
  rw [hm] at pay
  apply le_trans _ pay
  rw [hK,←bernsteinSound (by decide : 7 ≤ 16) twentyFourCell.1]
  apply (div_le_iff₀ (by norm_num [scale])).mpr
  have cast : (markNumerator 16 (probTick 16 67092):ℝ) ≤
      (priceTick 24 0:ℝ)*(scale:ℝ)^16 := by exact_mod_cast twentyFourCell.2
  exact cast.trans_eq (by ring)

end TriangleFreeTransition.Cap77PositiveLow64
