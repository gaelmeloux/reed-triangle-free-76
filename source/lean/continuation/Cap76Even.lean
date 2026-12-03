import Cap76Cover
import Cap79Singletons
import Cap81TripleStar
import UpperGraphFit
import PositiveListLaw

namespace TriangleFreeTransition.Cap76Even
open Finset UpperCount PairStar TripleStar Cap76Cover

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem listLines (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 40) :
    1 ≤ 40*(1/(n:ℝ))-39*(w n/(n:ℝ)) ∧
    1/(n:ℝ) ≤ 14.66/75 + 7*(w n/(n:ℝ)) ∧
    1/(n:ℝ) ≤ 12.26/75 + 11.1*(w n/(n:ℝ)) := by
  interval_cases n <;> norm_num [w]

set_option maxHeartbeats 2000000 in
private theorem expChart (v : ℚ × ℚ) (hv : v ∈ chart) : Real.exp (v.1:ℝ) ≤ (v.2:ℝ) := by
  have ht : (0:ℝ) ≤ (v.1:ℝ)/4 ∧ (v.1:ℝ)/4 ≤ 1 := by
    simp [chart] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h := Real.exp_bound' ht.1 ht.2 (n := 15) (by decide)
  have z := pow_le_pow_left₀ (Real.exp_pos _).le h 4
  rw [←Real.exp_natCast_mul,show (4:ℕ)*((v.1:ℝ)/4) = (v.1:ℝ) by push_cast; ring] at z
  apply z.trans
  simp [chart] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem fit (t : ℝ) (ht : growthTime ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    charge t n ≤ growthCost + (t-growthCost)*w n := by
  by_cases singleton : n = 1
  · simp [singleton,chargeOne,w]
  · have stable : charge t n = charge growthTime n := by
      by_cases small : n < 8
      · interval_cases n <;> simp_all [charge]
      · simp [charge,small,listRemainder,singleton]
    rw [stable]
    exact (growthEnvelope n hn).trans (by
      linarith only [mul_le_mul_of_nonneg_right ht (wNonneg n)])

omit [Fintype V] in
private theorem tangent (q : ℕ) (W : Finset V) (L : V → Finset (Fin q))
    (pos : ∀ i ∈ W, 0 < (L i).card) (t E : ℝ) (ht : 0 ≤ t) (hE : Real.exp t ≤ E)
    (fit : ∀ n, 1 ≤ n → n ≤ q → charge t n ≤ growthCost+(t-growthCost)*w n) :
    (1+t)*q - W.card - growthCost*(∑ i ∈ W, 1/((L i).card:ℝ)) -
      (t-growthCost)*(∑ i ∈ W, w (L i).card/((L i).card:ℝ)) ≤
        E*(∑ a, ∏ i ∈ W, avoidCoupon (L i) a) := by
  have hb := PositiveMark.chargeMeanBound charge chargeNonneg chargeOne chargeSurvival W L ht pos
  simp only [Fintype.card_fin] at hb
  have per (i) (hi : i ∈ W) :
      charge t (L i).card/((L i).card:ℝ) ≤ growthCost*(1/((L i).card:ℝ)) +
          (t-growthCost)*(w (L i).card/((L i).card:ℝ)) := by
    have h := div_le_div_of_nonneg_right (fit _ (pos i hi) (by simpa using (L i).card_le_univ))
      (Nat.cast_nonneg (L i).card : (0:ℝ) ≤ _)
    linarith only [h,show (growthCost+(t-growthCost)*w (L i).card)/((L i).card:ℝ) =
      growthCost*(1/((L i).card:ℝ))+(t-growthCost)*(w (L i).card/((L i).card:ℝ)) by ring]
  have h := sum_le_sum per
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  have A0 : 0 ≤ ∑ a, ∏ i ∈ W, avoidCoupon (L i) a :=
    sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold avoidCoupon; positivity))
  linarith only [hb,h,mul_le_mul_of_nonneg_right hE A0]


omit [Fintype V] in
private theorem statisticFloors (W : Finset V) (s : V → ℕ) (hs : ∀ i ∈ W, 1 ≤ s i) :
    max 0 ((∑ i ∈ W, 1/(s i:ℝ))-1)*(∑ i ∈ W, w (s i)/(s i:ℝ)) ≤ pairs W w s ∧
    max 0 ((∑ i ∈ W, 1/(s i:ℝ))-2)*pairs W w s ≤ triples W w s := by
  have x1 (i) (hi : i ∈ W) : 1/(s i:ℝ) ≤ 1 :=
    (div_le_one₀ (by exact_mod_cast hs i hi : (0:ℝ) < s i)).mpr (by exact_mod_cast hs i hi)
  have x0 (i) : 0 ≤ 1/(s i:ℝ) := by positivity
  have y0 (i) : 0 ≤ w (s i)/(s i:ℝ) := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have once (i) (hi : i ∈ W) :
      max 0 ((∑ a ∈ W, 1/(s a:ℝ))-1) ≤ ∑ a ∈ W.erase i, 1/(s a:ℝ) := by
    apply max_le (sum_nonneg (fun a _ => x0 a))
    linarith only [sum_erase_add W (fun a => 1/(s a:ℝ)) hi,x1 i hi]
  have twice (i) (hi : i ∈ W) (j) (hj : j ∈ W.erase i) :
      max 0 ((∑ a ∈ W, 1/(s a:ℝ))-2) ≤ ∑ a ∈ (W.erase i).erase j, 1/(s a:ℝ) := by
    apply max_le (sum_nonneg (fun a _ => x0 a))
    linarith only [sum_erase_add W (fun a => 1/(s a:ℝ)) hi,
      sum_erase_add (W.erase i) (fun a => 1/(s a:ℝ)) hj,x1 i hi,x1 j (mem_of_mem_erase hj)]
  rw [pairs_eq_nested]
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply (mul_le_mul_of_nonneg_right (once i hi) (y0 i)).trans_eq
    rw [sum_mul]
    apply sum_congr rfl
    intros
    ring
  · unfold triples
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    apply (mul_le_mul_of_nonneg_right (twice i hi j hj) (div_nonneg (y0 i) (Nat.cast_nonneg _))).trans_eq
    rw [sum_mul]
    apply sum_congr rfl
    intros
    ring

/-- The cubic comparison for all configurations, including empty rows. -/
theorem cap76ListLaw (W : Finset V) (hW : W.card < 76) (L : V → Finset (Fin 40)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
      (0.067+0.001025*pairs W w (fun i => (L i).card) +
        0.0000545*triples W w (fun i => (L i).card)) := by
  let S i := (L i).card
  let x i := 1/(S i:ℝ)
  let y i := w (S i)/(S i:ℝ)
  let R := ∑ i ∈ W, x i
  let U := ∑ i ∈ W, y i
  let M := ∏ i ∈ W, (S i:ℝ)
  let A := ∑ a, ∏ i ∈ W, avoidCoupon (L i) a
  let Z := ∑ g ∈ starChoices W L, w (missCount g)
  have trivial : Z ≤ M := by
    refine (sum_le_sum (s:=starChoices W L) (fun g _ => wLeOne (missCount g))).trans_eq ?_
    simp [M,S,card_starChoices]
  by_cases pos : ∀ i ∈ W, 0 < S i
  · have Mpos : 0 < M := prod_pos (fun i hi => Nat.cast_pos.mpr (pos i hi))
    have ub (i : V) : S i ≤ 40 := by simpa [S] using (L i).card_le_univ
    have hd : (W.card:ℝ) ≤ 75 := by exact_mod_cast (show W.card ≤ 75 by omega)
    have hu : 0 ≤ U := sum_nonneg (fun i _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _))
    have hA : 0 ≤ A := sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold avoidCoupon; positivity))
    have hur : U ≤ R := sum_le_sum (fun i _ => div_le_div_of_nonneg_right (wLeOne _) (Nat.cast_nonneg _))
    have hr : R ≤ 75 := by
      have hx (i) (hi : i ∈ W) : x i ≤ 1 :=
        (div_le_one₀ (by exact_mod_cast pos i hi : 0 < (S i:ℝ))).mpr (by exact_mod_cast pos i hi)
      exact (sum_le_sum hx).trans (by simpa using hd)
    have lines (i) (hi : i ∈ W) := listLines (S i) (pos i hi) (ub i)
    have dlim := sum_le_sum (s:=W) (fun i hi => (lines i hi).1)
    have l1 := sum_le_sum (s:=W) (fun i hi => (lines i hi).2.1)
    have l2 := sum_le_sum (s:=W) (fun i hi => (lines i hi).2.2)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at dlim l1 l2
    let mNat := (Cap79Singletons.singles W L).card
    let m : ℝ := mNat
    have sub : Cap79Singletons.singles W L ⊆ W := filter_subset _ _
    have force (i) (hi : i ∈ Cap79Singletons.singles W L) : S i = 1 := (mem_filter.mp hi).2
    have smark : (∑ i ∈ Cap79Singletons.singles W L, y i) = m := by
      calc _ = ∑ _i ∈ Cap79Singletons.singles W L, (1:ℝ) :=
                 sum_congr rfl (fun i hi => by simp [y,force i hi,w])
           _ = _ := by simp [m,mNat]
    have mU : m ≤ U := smark ▸ sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _))
    by_cases many : 40 < mNat
    · have m40 : (40:ℝ) ≤ m := by
        change (40:ℝ) ≤ (mNat:ℝ)
        exact_mod_cast (show 40 ≤ mNat by omega)
      have floors := statisticFloors W S pos
      have u40 : 40 ≤ U := m40.trans mU
      have r40 : 40 ≤ R := u40.trans hur
      have p40 : 1560 ≤ pairs W w S := by
        have p := (mul_le_mul (a:=39) (b:=max 0 (R-1)) (c:=40) (d:=U)
          ((by linarith only [r40] : 39 ≤ R-1).trans (le_max_right _ _)) u40 (by norm_num)
          (le_max_left _ _)).trans floors.1
        norm_num at p
        exact p
      have t0 : 0 ≤ triples W w S := (mul_nonneg (le_max_left _ _) (by linarith : 0 ≤ pairs W w S)).trans floors.2
      exact trivial.trans (le_mul_of_one_le_right Mpos.le (by linarith only [p40,t0]))
    have mf : mNat ≤ 40 := Nat.le_of_not_gt many
    have mw : 0 ≤ m := Nat.cast_nonneg _
    have mu' : U ≤ 0.134*R+0.866*m := by
      have p (i) (hi : i ∈ W) : y i ≤ 0.134*x i +
          (if (L i).card = 1 then 0.866 else 0) := by
        have v (s : ℕ) (a : 1 ≤ s) (b : s ≤ 40) :
            w s/(s:ℝ) ≤ 0.134*(1/(s:ℝ)) + (if s = 1 then 0.866 else 0) := by
          interval_cases s <;> norm_num [w]
        exact v (S i) (pos i hi) (ub i)
      have rat := sum_le_sum p
      simp only [sum_add_distrib,←mul_sum] at rat
      have cnt : (∑ i ∈ W, if (L i).card = 1 then (0.866:ℝ) else 0) = 0.866*m := by
        rw [←sum_filter]
        simp [m,mNat,Cap79Singletons.singles,mul_comm]
      rw [cnt] at rat
      exact rat
    let de : ℝ := min (W.card:ℝ) (m + (40-m)*(R-m))
    have de1 : de ≤ (W.card:ℝ) := min_le_left .. 
    have de2 : de ≤ m+(40-m)*(R-m) := min_le_right .. 
    have tan (v : ℚ × ℚ) (hv : v ∈ chart) :
        (1+(v.1:ℝ))*40-de-0.551314*R-((v.1:ℝ)-0.551314)*U ≤ (v.2:ℝ)*A := by
      have ht : growthTime ≤ (v.1:ℝ) := by
        simp [chart] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [growthTime]
      have tn := tangent 40 W L pos (v.1:ℝ) (v.2:ℝ) (le_trans (by norm_num [growthTime]) ht)
        (expChart v hv) (fun n hn _ => fit _ ht n hn)
      have te := Cap79Singletons.effectiveDegreeTangent W L pos mf (v.1:ℝ) growthCost
        (le_trans (by norm_num [growthTime]) ht) (fun i hi => fit _ ht _ (pos i hi))
      have hE := expChart v hv
      have scaled := mul_le_mul_of_nonneg_right hE hA
      change (1+(v.1:ℝ))*40-(m+(40-m)*(R-m))-growthCost*R-((v.1:ℝ)-growthCost)*U ≤ Real.exp v.1*A at te
      dsimp only [de]
      rw [show (0.551314:ℝ) = growthCost by norm_num [growthCost]]
      rcases le_total (W.card:ℝ) (m+(40-m)*(R-m)) with h | h
      · rw [min_eq_left h]
        exact tn
      · rw [min_eq_right h]
        exact te.trans scaled
    have floors := statisticFloors W S pos
    have result := cap76Scalar de R U A (pairs W w S) (triples W w S) (Z/M)
      hu hA hur hr (de1.trans hd) (de1.trans dlim)
      ⟨m,mw,by change (mNat:ℝ) ≤ 40; exact_mod_cast mf,mU,mU.trans hur,mu',de2⟩ (by dsimp [R,U,x,y]; linarith only [l1,hd])
      (by dsimp [R,U,x,y]; linarith only [l2,hd]) floors.1 floors.2 tan
      ((div_le_one Mpos).mpr trivial) (fun tick ht ha => by
        have c := Cap76Cover.coupon W L tick ht ha
        exact (div_le_iff₀ Mpos).mpr (by rw [mul_comm]; exact c))
    simpa [mul_comm] using (div_le_iff₀ Mpos).mp result
  · push Not at pos
    obtain ⟨i,hi,h⟩ := pos
    have z : M=0 := prod_eq_zero hi (by simp [show S i = 0 by omega])
    change Z ≤ M*_
    simpa [z] using trivial

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Every finite simple triangle-free graph of maximum degree at most 76 has a proper 40-colouring. -/
theorem cap76 (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 76) : G.Colorable 40 := by
  classical
  apply colourableOfPairsTriples G 40 76 (by decide) tri cap w wNonneg wLeOne
    4.15 0.187 (Real.exp growthTime) growthCost (growthTime-growthCost) 0.067 0.001025 0.0000545
    (fun d => (1+growthTime)*40-d) (by norm_num) (by norm_num) (Real.exp_pos _)
    (by norm_num [growthCost]) (by norm_num [growthTime,growthCost]) (by norm_num) (by norm_num)
  · intro W L
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using PositiveMark.meanLaw charge chargeNonneg chargeOne
      chargeSurvival W L w growthTime growthCost (growthTime-growthCost)
      (by norm_num [growthTime]) growthEnvelope
  · exact cap76ListLaw
  · intro d hd
    have b : (d:ℝ) ≤ 76 := by exact_mod_cast hd
    dsimp only [growthTime,growthCost]
    linarith only [b]
  · intro d hd
    have b : (d:ℝ) ≤ 75 := by exact_mod_cast (show d ≤ 75 by omega)
    have ex : Real.exp growthTime ≤ 9.0617 := by
      convert expChart (2.20405,9.0617) (by simp [chart]) using 1; norm_num [growthTime]
    dsimp only [growthTime,growthCost] at ex ⊢
    linarith only [b,ex]
  · norm_num

end TriangleFreeTransition.Cap76Even
