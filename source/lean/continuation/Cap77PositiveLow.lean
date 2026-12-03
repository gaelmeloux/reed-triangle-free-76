import Cap77SingletonLarge

namespace TriangleFreeTransition.Cap77PositiveLow
open Finset UpperCount PairStar TripleStar
open Cap77RebalancedGraph Cap77SingletonLarge

private def scale : ℕ := 65536

private def costTick (m i : ℕ) : ℕ :=
  2000 * (63 - m) + 773 * min (2 * (i + 1)) (63 - m)

private def baseDen (m : ℕ) : ℕ := 2000 * 128 * (40 - m)

private def probabilityTick (m i : ℕ) : ℕ :=
  scale * (baseDen m - costTick m i)^128 / (baseDen m)^128

private def priceTick (m i : ℕ) : ℕ :=
  72500 + 5700 * m + 1237 * m * (m-1+i) + 4 * m * (m-1) * (m-2)

private def bernstein (n a : ℕ) : ℕ :=
  ((List.range 8).map (fun j =>
    Cap77WidthChart.markNat j * n.choose j * a^j * (scale-a)^(n-j))).sum

private def cell (m i : ℕ) : Bool :=
  let a := probabilityTick m i
  decide (a ≤ scale) &&
  decide (bernstein (40-m) a ≤ priceTick m i * scale^(40-m))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table :
    (List.range 24).all (fun k => (List.range ((63-(k+1))/2+1)).all (cell (k+1))) = true := by
  decide +kernel

private theorem cellFacts {m i : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 24) (hi : i ≤ (63-m)/2) :
    probabilityTick m i ≤ scale ∧
    bernstein (40-m) (probabilityTick m i) ≤ priceTick m i * scale^(40-m) := by
  have h := List.all_eq_true.mp table (m-1) (List.mem_range.mpr (by omega))
  rw [show m-1+1=m by omega] at h
  have h' := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simpa only [cell,Bool.and_eq_true,decide_eq_true_eq] using h'

private theorem bernsteinSound {n a : ℕ} (hn : 7 ≤ n) (ha : a ≤ scale) :
    (bernstein n a:ℝ)/(1000000*(scale:ℝ)^n) =
      Cap79Prefix.binomial n ((a:ℝ)/scale) phi := by
  let D : ℝ := scale
  let p : ℝ := (a:ℝ)/D
  have positive : 0 < D := by norm_num [D,scale]
  have complement : 1-p = (D-(a:ℝ))/D := by dsimp [p]; rw [sub_div,div_self positive.ne']
  let coeff (j : ℕ) := (Cap77WidthChart.markNat j:ℝ)*(n.choose j:ℝ)*(a:ℝ)^j*(D-a)^(n-j)
  let term (j : ℕ) := (n.choose j:ℝ)*p^j*(1-p)^(n-j)*phi j
  have num : (bernstein n a:ℝ) = ∑ j ∈ range 8, coeff j := by
    unfold bernstein
    rw [←List.sum_toFinset _ List.nodup_range]
    rw [show (List.range 8).toFinset = Finset.range 8 by decide]
    simp [coeff,D,Nat.cast_sub ha]
  have terms (j : ℕ) (hj : j ∈ range 8) : coeff j/(1000000*D^n) = term j := by
    have e : j+(n-j)=n := by have := mem_range.mp hj; omega
    have power : D^n = D^j * D^(n-j) := by rw [←pow_add,e]
    unfold coeff term
    rw [Cap77WidthMeasure.markCoefficient,complement,show p = (a:ℝ)/D by rfl,div_pow,div_pow,power]
    field_simp [positive.ne']
  rw [num]
  change ((∑ j ∈ range 8, coeff j)/(1000000*D^n)) = ∑ j ∈ range (n+1), term j
  rw [sum_div]
  calc
    _ = ∑ j ∈ range 8, term j := sum_congr rfl terms
    _ = _ := sum_subset (range_mono (by omega)) fun j _ notMem => by
      have tail : 8 ≤ j := by simpa using notMem
      simp [term,phiTail j tail]

set_option maxRecDepth 8192 in
private theorem probabilitySound {m i : ℕ} (hm : m ≤ 24) :
    (probabilityTick m i:ℝ)/scale ≤
      Real.exp (-(costTick m i:ℝ)/(2000*((40-m:ℕ):ℝ))) := by
  let D : ℝ := baseDen m
  let C : ℝ := costTick m i
  have hn : (0:ℝ) < ((40-m:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 40-m)
  have Dform : D = 2000*128*((40-m:ℕ):ℝ) := by norm_num [D,baseDen]
  have hD : 0 < D := by rw [Dform]; positivity
  have cb : costTick m i ≤ baseDen m := by
    have bound := min_le_right (2*(i+1)) (63-m)
    unfold costTick baseDen
    omega
  have hC : C ≤ D := by
    dsimp [C,D]
    exact_mod_cast cb
  have pol : ((probabilityTick m i:ℝ)/scale) ≤ (1-C/D)^128 := by
    have floor : probabilityTick m i * (baseDen m)^128 ≤ scale*(baseDen m-costTick m i)^128 :=
      Nat.div_mul_le_self _ _
    have castFloor : (probabilityTick m i:ℝ)*D^128 ≤ (scale:ℝ)*(D-C)^128 := by
      dsimp only [D,C]
      exact_mod_cast floor
    have sc : (0:ℝ) < scale := by norm_num [scale]
    have power : 0 < D^128 := pow_pos hD _
    apply (div_le_iff₀ sc).mpr
    have divExpr : 1-C/D = (D-C)/D := by rw [sub_div,div_self hD.ne']
    rw [divExpr,div_pow,div_mul_eq_mul_div]
    apply (le_div_iff₀ power).mpr
    simpa only [mul_comm] using castFloor
  refine pol.trans ?_
  have step : 1-C/D ≤ Real.exp (-C/D) := by
    rw [neg_div]
    simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(C/D))
  have powered := pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ hC hD.le)) step 128
  rw [←Real.exp_natCast_mul] at powered
  have arg : (128:ℝ)*(-C/D) = -(costTick m i:ℝ)/(2000*((40-m:ℕ):ℝ)) := by
    rw [Dform]
    dsimp [C]
    field_simp [hn.ne']
  change (1-C/D)^128 ≤ Real.exp ((128:ℝ)*(-C/D)) at powered
  rwa [arg] at powered

private theorem rowTable :
    (List.range 39).all (fun k => decide (1000*((k+2:ℕ):ℤ)*
      (Cap77WidthChart.rowTicks[k]!).logCostHi ≤
      (Cap77WidthChart.scale:ℤ)*(1000*((k+2:ℕ):ℤ)+773))) = true := by decide +kernel

private theorem widthCostLe {s : ℕ} (two : 2 ≤ s) (forty : s ≤ 40) :
    (s:ℝ)*Cap79Mean.logCost s ≤ 1+0.773/(s:ℝ) := by
  have hk : s-2 < 39 := by omega
  have table := List.all_eq_true.mp rowTable (s-2) (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq] at table
  have logs := (Cap77WidthChart.rowLogs hk).2.1
  let S : ℝ := ((s-2+2:ℕ):ℝ)
  let t : ℝ := (Cap77WidthChart.rowTicks[s-2]!).logCostHi
  let D : ℝ := Cap77WidthChart.scale
  have hd : 0 < D := by norm_num [D,Cap77WidthChart.scale]
  have hs : 0 < S := by dsimp [S]; positivity
  have checked : 1000*S*t ≤ D*(1000*S+773) := by
    dsimp only [D,S,t]
    exact_mod_cast table
  have tab : t/D ≤ 1+0.773/S := by
    apply (div_le_iff₀ hd).mpr
    apply (mul_le_mul_iff_right₀ (show 0 < (1000:ℝ)*S by positivity)).mp
    exact checked.trans_eq (by field_simp [hs.ne']; ring)
  unfold Cap79Mean.logCost
  simpa only [S,show s-2+2=s by omega] using logs.trans tab

private theorem tracked {I : Type*} [DecidableEq I] (U : Finset I) (L : I → Finset (Fin 40)) :
    ∃ K : Finset (Fin 40), K.card = 40-(singletonRows U L).card ∧
      ∀ i ∈ singletonRows U L, Disjoint K (L i) := by
  classical
  let B := singletonRows U L
  let F := B.biUnion L
  have f : F.card ≤ B.card := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (fun i (hi : i ∈ B) => (mem_filter.mp hi).2)]
    simp
  let A := univ \ F
  have cardA : A.card = 40-F.card := by
    simp [A,card_sdiff_of_subset (subset_univ F),card_univ,Fintype.card_fin]
  obtain ⟨K,hK,cardK⟩ := exists_subset_card_eq (show 40-B.card ≤ A.card by omega)
  refine ⟨K,cardK,?_⟩
  intro i hi
  refine disjoint_left.mpr fun c hc hL => (mem_sdiff.mp (hK hc)).2 ?_
  exact mem_biUnion.mpr ⟨i,hi,hL⟩

private theorem costBound {I : Type*} [DecidableEq I] (U : Finset I) (L : I → Finset (Fin 40))
    (cap : U.card ≤ 63) (positive : ∀ i ∈ U, 0 < (L i).card) :
    let B := singletonRows U L
    let r : ℝ := ∑ i ∈ U \ B, 1/((L i).card:ℝ)
    let m := B.card
    0 ≤ r ∧ r ≤ ((63-m:ℕ):ℝ)/2 ∧
      Cap77ZeroFibre.widthCost (U \ B) (fun i => (L i).card) ≤ ((63-m:ℕ):ℝ)+0.773*r := by
  dsimp only
  let B := singletonRows U L
  let R := U \ B
  have sub : B ⊆ U := filter_subset _ _
  have bound : R.card ≤ 63-B.card := by
    rw [show R.card = U.card-B.card from card_sdiff_of_subset sub]
    omega
  have valid (i : I) (hi : i ∈ R) : 2 ≤ (L i).card := by
    obtain ⟨hU,hB⟩ := mem_sdiff.mp hi
    have h := positive i hU
    have ne : (L i).card ≠ 1 := fun e => hB (mem_filter.mpr ⟨hU,e⟩)
    omega
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_,?_⟩
  · have row (i : I) (hi : i ∈ R) : 1/((L i).card:ℝ) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast valid i hi)
    have total := sum_le_sum row
    simp only [sum_const,nsmul_eq_mul] at total
    linarith only [total,show (R.card:ℝ) ≤ ((63-B.card:ℕ):ℝ) by exact_mod_cast bound]
  · have row (i : I) (hi : i ∈ R) :
        ((L i).card:ℝ)*Cap79Mean.logCost (L i).card ≤ 1+0.773*(1/((L i).card:ℝ)) := by
      simpa only [div_eq_mul_inv,one_mul] using widthCostLe (valid i hi)
        (by simpa using card_le_card (subset_univ (L i)))
    have total := sum_le_sum row
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at total
    unfold Cap77ZeroFibre.widthCost
    change (∑ i ∈ R, _) ≤ _
    linarith only [total,show (R.card:ℝ) ≤ ((63-B.card:ℕ):ℝ) by exact_mod_cast bound]

private theorem payment {I : Type*} [DecidableEq I]
    (U : Finset I) (L : I → Finset (Fin 40)) (i : ℕ)
    (low : (i:ℝ) ≤ ∑ j ∈ U \ singletonRows U L, 1/((L j).card:ℝ)) :
    (priceTick (singletonRows U L).card i:ℝ)/1000000 ≤
      Cap77NarrowBudget.price U (fun j => (L j).card) 0.0725 0.0057 := by
  let B := singletonRows U L
  let m := B.card
  let s (j : I) := (L j).card
  let x (j : I) := 1/(s j:ℝ)
  let y (j : I) := w (s j)/(s j:ℝ)
  have sub : B ⊆ U := filter_subset _ _
  have ny (j : I) : 0 ≤ y j := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have xo (j : I) (hj : j ∈ B) : x j = 1 := by simp [x,s,(mem_filter.mp hj).2]
  have yo (j : I) (hj : j ∈ B) : y j = 1 := by simp [y,s,(mem_filter.mp hj).2,w]
  have xb : (∑ j ∈ B, x j) = (m:ℝ) := by rw [sum_congr rfl xo]; simp [m]
  have yb : (∑ j ∈ B, y j) = (m:ℝ) := by rw [sum_congr rfl yo]; simp [m]
  have first : (m:ℝ) ≤ Cap77NarrowBudget.first U s := by
    change (m:ℝ) ≤ ∑ j ∈ U, y j
    rw [←yb]
    exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ => ny j
  have pair : ((m*(m-1+i):ℕ):ℝ) ≤ pairs U w s := by
    rw [pairs_eq_nested]
    change _ ≤ ∑ j ∈ U, ∑ k ∈ U.erase j, y j/(s k:ℝ)
    have row (j : I) (hj : j ∈ B) : ((m-1+i:ℕ):ℝ) ≤ ∑ k ∈ U.erase j, y j/(s k:ℝ) := by
      rw [yo j hj]
      change _ ≤ ∑ k ∈ U.erase j, x k
      have total := sum_erase_add U x (sub hj)
      rw [xo j hj,←sum_sdiff (f:=x) sub,xb] at total
      have h : 1 ≤ m := card_pos.mpr ⟨j,hj⟩
      push_cast [Nat.cast_sub h]
      linarith only [low,total]
    calc
      _ = ∑ _ ∈ B, ((m-1+i:ℕ):ℝ) := by push_cast; simp [m]; ring
      _ ≤ ∑ j ∈ B, ∑ k ∈ U.erase j, y j/(s k:ℝ) := sum_le_sum row
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun j _ _ => sum_nonneg fun k _ =>
        div_nonneg (ny j) (Nat.cast_nonneg _)
  have triple : ((m*(m-1)*(m-2):ℕ):ℝ) ≤ triples U w s := by
    unfold triples
    let pay (j k l : I) := y j/(s k:ℝ)/(s l:ℝ)
    change _ ≤ ∑ j ∈ U, ∑ k ∈ U.erase j, ∑ l ∈ (U.erase j).erase k, pay j k l
    have nonneg (j k l : I) : 0 ≤ pay j k l :=
      div_nonneg (div_nonneg (ny j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have row (j : I) (hj : j ∈ B) :
        (∑ k ∈ B.erase j, ∑ l ∈ (B.erase j).erase k, pay j k l) = ((m-1)*(m-2):ℕ) := by
      have inner (k : I) (hk : k ∈ B.erase j) :
          (∑ l ∈ (B.erase j).erase k, pay j k l) = ((m-2:ℕ):ℝ) := by
        have ones (l : I) (hl : l ∈ (B.erase j).erase k) : pay j k l = 1 := by
          simp [pay,yo j hj,s,(mem_filter.mp (mem_of_mem_erase hk)).2,
            (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hl))).2]
        rw [sum_congr rfl ones]
        simp [card_erase_of_mem hk,card_erase_of_mem hj,m,Nat.sub_sub]
      rw [sum_congr rfl inner]
      simp [card_erase_of_mem hj,m]
    calc
      _ = ∑ j ∈ B, ∑ k ∈ B.erase j, ∑ l ∈ (B.erase j).erase k, pay j k l := by
        rw [sum_congr rfl row]
        push_cast
        simp [m,mul_assoc]
      _ ≤ ∑ j ∈ B, ∑ k ∈ U.erase j, ∑ l ∈ (U.erase j).erase k, pay j k l := by
        apply sum_le_sum
        intro j _
        have smaller : B.erase j ⊆ U.erase j := erase_subset_erase j sub
        calc
          _ ≤ ∑ k ∈ B.erase j, ∑ l ∈ (U.erase j).erase k, pay j k l := by
            apply sum_le_sum
            intro k _
            exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase k smaller) fun l _ _ =>
              nonneg j k l
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg smaller fun k _ _ =>
            sum_nonneg fun l _ => nonneg j k l
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
        sum_nonneg fun k _ => sum_nonneg fun l _ => nonneg j k l
  change (priceTick m i:ℝ)/1000000 ≤ Cap77NarrowBudget.price U s 0.0725 0.0057
  rw [show (priceTick m i:ℝ)/1000000 =
      0.0725+0.0057*m+0.001237*((m*(m-1+i):ℕ):ℝ)+0.000004*((m*(m-1)*(m-2):ℕ):ℝ) by
    unfold priceTick
    push_cast
    ring]
  unfold Cap77NarrowBudget.price
  linarith only [first,pair,triple]

/-- Every positive list system with at most 63 rows and 1–24 singleton rows pays the low price. -/
theorem rawMiddle63 {I : Type*} [DecidableEq I] (U : Finset I) (L : I → Finset (Fin 40))
    (cap : U.card ≤ 63) (positive : ∀ i ∈ U, 0 < (L i).card)
    (hm : 1 ≤ (singletonRows U L).card) (hm' : (singletonRows U L).card ≤ 24) :
    Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  let B := singletonRows U L
  let m := B.card
  change 1 ≤ m at hm
  change m ≤ 24 at hm'
  let R := U \ B
  let r : ℝ := ∑ j ∈ R, 1/((L j).card:ℝ)
  let n := 40-m
  let c := Cap77ZeroFibre.widthCost R (fun j => (L j).card)
  have rFacts : 0 ≤ r ∧ r ≤ ((63-m:ℕ):ℝ)/2 ∧ c ≤ ((63-m:ℕ):ℝ)+0.773*r :=
    costBound U L cap positive
  let i := ⌊r⌋₊
  have lo : (i:ℝ) ≤ r := Nat.floor_le rFacts.1
  have fit : i ≤ (63-m)/2 := by
    have mul : 2*(i:ℝ) ≤ ((63-m:ℕ):ℝ) := by linarith only [lo,rFacts.2.1]
    have nat : 2*i ≤ 63-m := by exact_mod_cast mul
    omega
  have hi : 2*r ≤ ((min (2*(i+1)) (63-m):ℕ):ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · have h := Nat.lt_floor_add_one r
      push_cast
      linarith only [h]
    · linarith only [rFacts.2.1]
  have cv : c ≤ (costTick m i:ℝ)/2000 := by
    unfold costTick
    push_cast at hi ⊢
    linarith only [hi,rFacts.2.2]
  obtain ⟨tickRange,good⟩ := cellFacts hm hm' fit
  let p := (probabilityTick m i:ℝ)/scale
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    have c0 : (0:ℝ) < scale := by norm_num [scale]
    refine ⟨by dsimp [p]; positivity,?_⟩
    exact (div_le_one c0).mpr (by exact_mod_cast tickRange)
  obtain ⟨K,hK,away⟩ := tracked U L
  change K.card = n at hK
  have hn : 0 < K.card := by rw [hK]; dsimp [n]; omega
  have hn' : (0:ℝ) < K.card := by exact_mod_cast hn
  let load := ∑ j ∈ R,
    ((min (L j).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L j).card
  have loadLe : load ≤ c := by
    unfold load c Cap77ZeroFibre.widthCost
    apply sum_le_sum
    intro j hj
    have hu := (mem_sdiff.mp hj).1
    have ne : (L j).card ≠ 1 := fun e => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hu,e⟩)
    have wide : 2 ≤ (L j).card := by have := positive j hu; omega
    have two : (2:ℝ) ≤ (L j).card := by exact_mod_cast wide
    have logNonneg : 0 ≤ Cap79Mean.logCost (L j).card := by
      unfold Cap79Mean.logCost
      apply Real.log_nonneg
      exact (one_le_div₀ (by linarith)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left (L j).card K.card) logNonneg
  have padded := probabilitySound (i:=i) hm'
  change p ≤ Real.exp (-(costTick m i:ℝ)/(2000*(n:ℝ))) at padded
  rw [←hK] at padded
  have pLower : p ≤ Real.exp (-load/K.card) := by
    apply padded.trans (Real.exp_le_exp.mpr ?_)
    rw [show -(costTick m i:ℝ)/(2000*(K.card:ℝ)) =
      (-(costTick m i:ℝ)/2000)/(K.card:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [cv,loadLe]) hn'.le
  have mean := Cap79Mean.meanOn U L K positive
    (fun j hj a ha => (disjoint_left.mp (away j hj)) ha) hn
  have means := (mul_le_mul_of_nonneg_left pLower hn'.le).trans mean
  have raw := Cap79Prefix.prefixBound U L K p hp phi Cap77ZeroFibre.phiAntitone phiConvex means
  rw [hK] at raw
  have number : (bernstein n (probabilityTick m i):ℝ) ≤ (priceTick m i:ℝ)*(scale:ℝ)^n := by
    exact_mod_cast good
  have pass : Cap79Prefix.binomial n p phi ≤ (priceTick m i:ℝ)/1000000 := by
    rw [←bernsteinSound (show 7 ≤ n by dsimp [n]; omega) tickRange]
    have positive : (0:ℝ) < (scale:ℝ)^n := by exact pow_pos (by norm_num [scale]) _
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ _ := number
      _ = _ := by ring
  unfold Pays
  exact (sum_le_sum (fun f _ => wLePhi (missCount f))).trans
    (raw.trans (mul_le_mul_of_nonneg_left (pass.trans (payment U L i lo))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)))

/-- The remaining low-price premise starts at degree 64. The top-price premise stays at degree 76. -/
theorem cap77OfPositiveAbove63 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 64 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 1 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 24 →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 1 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 24 →
        Pays U L (price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  apply cap77OfMiddleSingletons G tri cap _ top
  intro U _ upper L positive hm hm'
  by_cases small : U.card ≤ 63
  · exact rawMiddle63 U L small positive hm hm'
  · exact low U (by omega) upper L positive hm hm'

end TriangleFreeTransition.Cap77PositiveLow
