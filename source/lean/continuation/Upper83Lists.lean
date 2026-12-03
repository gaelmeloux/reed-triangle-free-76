import Upper83Scalar
import Cap83DualStar
import UpperGraph
import UpperEnvelope

namespace TriangleFreeTransition.Upper83Lists
open Finset UpperCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three affine constraints are checked on the entire 43-colour list alphabet. -/
private theorem listLines (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 43) :
    1 ≤ 43*(1/(n:ℝ))-42*(w n/(n:ℝ)) ∧
    1/(n:ℝ) ≤ 16.1/82 + 7*(w n/(n:ℝ)) ∧
    1/(n:ℝ) ≤ 13.4/82 + 11.1*(w n/(n:ℝ)) := by
  interval_cases n <;> norm_num [w]

theorem expGrowthUpper : Real.exp growthTime ≤ 9.06165 := by
  have h := Real.exp_bound' (by norm_num [growthTime] : (0 : ℝ) ≤ growthTime / 4)
    (by norm_num [growthTime] : growthTime / 4 ≤ 1) (n := 15) (by decide)
  have b : Real.exp (growthTime / 4) ≤ 1.73500883 := by
    norm_num [growthTime,Finset.sum_range_succ,Nat.factorial] at h ⊢
    linarith only [h]
  have p := pow_le_pow_left₀ (Real.exp_pos _).le b 4
  rw [← Real.exp_natCast_mul] at p
  convert p.trans (by norm_num : (1.73500883 : ℝ)^4 ≤ 9.06165) using 1
  congr 1
  ring

private theorem expThreeUpper : Real.exp 3 ≤ 20.086 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  linarith only [h]

private theorem chargeThree (n : ℕ) (hn : 1 ≤ n) (_ : n ≤ 43) :
    charge 3 n ≤ growthCost + (3-growthCost)*w n := by
  by_cases small : n < 8
  · interval_cases n <;> norm_num [charge,growthCost,w]
  · have eq : charge 3 n = charge growthTime n := by
      simp [charge,small,listRemainder,show n ≠ 1 by omega]
    rw [eq]
    simpa only [wTail n (by omega),mul_zero,add_zero] using growthEnvelope n hn

omit [Fintype V] in
private theorem tangent (W : Finset V) (L : V → Finset (Fin 43))
    (pos : ∀ i ∈ W, 0 < (L i).card) (t E : ℝ) (ht : 0 ≤ t) (hE : Real.exp t ≤ E)
    (fit : ∀ n, 1 ≤ n → n ≤ 43 → charge t n ≤ growthCost+(t-growthCost)*w n) :
    (1+t)*43 - W.card - growthCost*(∑ i ∈ W, 1/((L i).card:ℝ)) -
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
private theorem coupon (W : Finset V) (L : V → Finset (Fin 43)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*prefactor*Real.exp (-gamma*(∑ a, ∏ i ∈ W, avoidCoupon (L i) a)) := by
  let A : ℝ := ∑ c, ∏ i ∈ W, avoidCoupon (L i) c
  have bounds (i : V) (c : Fin 43) : 0 ≤ avoidCoupon (L i) c ∧ avoidCoupon (L i) c ≤ 1 := by
    unfold avoidCoupon
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)⟩
  have h0 : 0 ≤ A := sum_nonneg (fun c _ => prod_nonneg (fun i _ => (bounds i c).1))
  have h1 : A ≤ 44 := by
    dsimp only [A]
    exact (sum_le_sum (s := (univ : Finset (Fin 43))) (g := fun _ => (1:ℝ))
      (fun c _ => prod_le_one₀ (fun i _ => (bounds i c).1) (fun i _ => (bounds i c).2))).trans (by norm_num)
  have major := sum_le_sum (s := starChoices W L) (fun g _ => wLePhi (missCount g))
  have bin := UpperBinomial.starConvexPadded W L phi phiConvex 44 (by decide) (by decide)
  have env := UpperEnvelope.binomialEnvelope A h0 h1
  simpa only [A,mul_assoc] using major.trans (bin.trans (mul_le_mul_of_nonneg_left env
    (prod_nonneg (fun i (_ : i ∈ W) => (Nat.cast_nonneg (L i).card : (0:ℝ) ≤ _)))))

omit [Fintype V] in
/-- The diagonal costs at most one unpaired copy of the total mark. -/
private theorem pairLower (W : Finset V) (s : V → ℕ) (hs : ∀ i ∈ W, 1 ≤ s i) :
    ((∑ i ∈ W, 1/(s i:ℝ))-1)*(∑ i ∈ W, w (s i)/(s i:ℝ)) ≤ PairStar.pairs W w s := by
  rw [PairStar.pairs_eq_nested, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [←sum_erase_add _ _ hj]
  have x : 1/(s j:ℝ) ≤ 1 := (div_le_one₀ (by exact_mod_cast hs j hj : (0:ℝ) < s j)).mpr
    (by exact_mod_cast hs j hj)
  have y : 0 ≤ w (s j)/(s j:ℝ) := div_nonneg (wNonneg (s j)) (Nat.cast_nonneg _)
  calc _ ≤ (∑ i ∈ W.erase j, 1/(s i:ℝ))*(w (s j)/(s j:ℝ)) :=
           mul_le_mul_of_nonneg_right (by linarith only [x]) y
       _ = _ := by rw [sum_mul]; apply sum_congr rfl; intros; ring

/-- The off-diagonal list majorant, including profiles with an empty row. -/
theorem cap83ListLaw (W : Finset V) (hW : W.card < 83) (L : V → Finset (Fin 43)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card : ℝ)) *
      (0.056 + (1/500)*PairStar.pairs W w (fun i => (L i).card)) := by
  let S i := (L i).card
  let x i := 1/(S i:ℝ)
  let y i := w (S i)/(S i:ℝ)
  let R := ∑ i ∈ W, x i
  let U := ∑ i ∈ W, y i
  let M : ℝ := ∏ i ∈ W, (S i:ℝ)
  let A : ℝ := ∑ a, ∏ i ∈ W, avoidCoupon (L i) a
  let P := PairStar.pairs W w S
  have M0 : 0 ≤ M := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have trivial : (∑ g ∈ starChoices W L, w (missCount g)) ≤ M := by
    refine (sum_le_sum (s := starChoices W L) (fun g _ => wLeOne (missCount g))).trans_eq ?_
    simp [M,S,card_starChoices]
  by_cases pos : ∀ i ∈ W, 0 < S i
  · have ub (i : V) : S i ≤ 43 := by simpa [S] using (L i).card_le_univ
    have hd : (W.card:ℝ) ≤ 82 := by exact_mod_cast (show W.card ≤ 82 by omega)
    have hu : 0 ≤ U := sum_nonneg (fun i _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _))
    have hP : 0 ≤ P := sum_nonneg (fun _ _ => div_nonneg (div_nonneg (wNonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hA : 0 ≤ A := sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold avoidCoupon; positivity))
    have hur : U ≤ R := sum_le_sum (fun i _ => div_le_div_of_nonneg_right (wLeOne _) (Nat.cast_nonneg _))
    have hr : R ≤ 82 := by
      have hx (i) (hi : i ∈ W) : x i ≤ 1 :=
        (div_le_one₀ (by exact_mod_cast pos i hi : 0 < (S i:ℝ))).mpr (by exact_mod_cast pos i hi)
      exact (sum_le_sum hx).trans (by simpa using hd)
    have ht (i) (hi : i ∈ W) := listLines (S i) (pos i hi) (ub i)
    have dlim := sum_le_sum (s:=W) (fun i hi => (ht i hi).1)
    have l1 := sum_le_sum (s:=W) (fun i hi => (ht i hi).2.1)
    have l2 := sum_le_sum (s:=W) (fun i hi => (ht i hi).2.2)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at dlim l1 l2
    have g := tangent W L pos growthTime 9.06165 (by norm_num [growthTime]) expGrowthUpper
      (fun n hn _ => growthEnvelope n hn)
    have g' := tangent W L pos 3 20.086 (by norm_num) expThreeUpper chargeThree
    have proof := Upper83Scalar.cap83Scalar W.card R U A P hu hP hA hur hr hd dlim
      (by dsimp [U,R,x,y]; linarith only [l1,hd]) (by dsimp [U,R,x,y]; linarith only [l2,hd])
      (pairLower W S pos) (by convert g using 1; norm_num [growthTime,growthCost,R,U,x,y,S,A])
      (by convert g' using 1; norm_num [growthCost,R,U,x,y,S,A])
    have cb := coupon W L
    have lo : (∑ g ∈ starChoices W L, w (missCount g)) ≤ M * min 1 (2.3252*Real.exp (-0.70592*A)) := by
      rw [mul_min_of_nonneg _ _ M0]
      apply le_min
      · simpa using trivial
      · rw [show (2.3252:ℝ) = prefactor by norm_num [prefactor], show (0.70592:ℝ) = gamma by norm_num [gamma]]
        simpa [M,A,S,mul_assoc] using cb
    exact lo.trans ((mul_le_mul_of_nonneg_left proof M0).trans_eq (by dsimp [M,P,S]; ring))
  · push Not at pos
    obtain ⟨i,hi,h⟩ := pos
    have z : M=0 := prod_eq_zero hi (by simp [show S i = 0 by omega])
    change _ ≤ M*_
    simpa [z] using trivial

end TriangleFreeTransition.Upper83Lists
