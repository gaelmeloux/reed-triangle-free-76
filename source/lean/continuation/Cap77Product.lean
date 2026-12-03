import Cap79FastMass
import Cap79Reward
import Cap79Profile

namespace TriangleFreeTransition.Cap77Product
open Finset UpperCount PairStar TripleStar

/-- The product price uses all unmarked deletion moments already present in the induction. -/
theorem graphProduct {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Inhabited C] (G : SimpleGraph V) (H U : Finset V) (sub : U ⊆ H)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (d : U.card ≤ 76)
    (budget : PositiveMark.DeletionBudget G C H U 4.1 w 0.15635) :
    (∑ h ∈ states (C := C) G H, ∏ i ∈ U, (1 + 2 / ((available G H h i).card : ℝ))) ≤
      (number G C H : ℝ) * (61/41)^76 := by
  have h := PositiveMark.productBudget G C H U sub ind w wNonneg wLeOne
    (by norm_num : (0:ℝ) ≤ 0.15635) budget (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 0)
  simp only [zero_mul, add_zero, one_div] at h
  have step : (1 + (4.1:ℝ)⁻¹ * 2) ^ U.card ≤ (61 / 41 : ℝ)^76 := by
    rw [show 1+(4.1:ℝ)⁻¹*2=61/41 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) d
  have scaled := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (number G C H) : (0:ℝ) ≤ _)
  rw [show (1-0.15635)*(1+(4.1:ℝ)⁻¹*2)^U.card + 0.15635*(1+(4.1:ℝ)⁻¹*2)^U.card =
    (1+(4.1:ℝ)⁻¹*2)^U.card by ring] at h
  simpa only [div_eq_mul_inv,mul_comm (2:ℝ)] using h.trans scaled

/-- A dyadic lower bound for the product on any collection of nonsingleton rows. -/
theorem productFloor {I : Type*} (W : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ W, 0 ≤ x i ∧ x i ≤ 1/2) (k : ℕ) (hk : (k:ℝ) ≤ 2*∑ i ∈ W, x i) :
    (2:ℝ)^k ≤ ∏ i ∈ W, (1+2*x i) := by
  rw [←Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hk).trans
  rw [mul_sum,Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  apply prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by norm_num) _)
  intro i hi
  have p := hx i hi
  simpa only [show (1:ℝ)+1=2 by norm_num,mul_one] using (rpow_one_add_le_one_add_mul_self (s:=(1:ℝ)) (by norm_num)
    (p:=2*x i) (by linarith only [p.1]) (by linarith only [p.2]))

/-- Every nonsingleton row lies above the supporting line through widths three and four. -/
private theorem widthLines (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 40) :
    0.143213*(1/(s:ℝ))-0.027998 ≤ w s/s ∧ w s/s ≤ 0.133884*(1/(s:ℝ)) := by
  interval_cases s <;> norm_num [w]

private theorem pairTripleFloors {I : Type*} [DecidableEq I] (W : Finset I) (s : I → ℕ)
    (hw : ∀ i ∈ W, 2 ≤ s i) :
    let r := ∑ i ∈ W, 1/(s i:ℝ)
    let u := ∑ i ∈ W, w (s i)/(s i:ℝ)
    u * max 0 (r-1/2) ≤ pairs W w s ∧
      pairs W w s * max 0 (r-1) ≤ triples W w s := by
  dsimp only
  let x := fun i => 1/(s i:ℝ)
  let y := fun i => w (s i)/(s i:ℝ)
  have hx (i) (hi : i ∈ W) : x i ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw i hi)
  have xp (i) : 0 ≤ x i := by dsimp [x]; positivity
  have yp (i) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have once (i) (hi : i ∈ W) :
      max 0 ((∑ j ∈ W, x j)-1/2) ≤ ∑ j ∈ W.erase i, x j := by
    apply max_le (sum_nonneg (fun j _ => xp j))
    linarith only [sum_erase_add W x hi,hx i hi]
  have twice (i) (hi : i ∈ W) (j) (hj : j ∈ W.erase i) :
      max 0 ((∑ a ∈ W, x a)-1) ≤ ∑ a ∈ (W.erase i).erase j, x a := by
    apply max_le (sum_nonneg (fun a _ => xp a))
    linarith only [sum_erase_add W x hi,sum_erase_add (W.erase i) x hj,hx i hi,
      hx j (mem_of_mem_erase hj)]
  rw [pairs_eq_nested]
  constructor
  · rw [sum_mul]
    apply sum_le_sum
    intro i hi
    apply (mul_le_mul_of_nonneg_left (once i hi) (yp i)).trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intros
    dsimp [x,y]
    ring
  · unfold triples
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_left (twice i hi j hj) (mul_nonneg (yp i) (xp j))
    rw [mul_sum] at h
    simpa [x,y,div_eq_mul_inv,mul_assoc] using h

structure Box where
  rl : ℚ
  rh : ℚ
  ul : ℚ
  uh : ℚ

def inside (b : Box) (r u : ℝ) : Prop :=
  (b.rl:ℝ) ≤ r ∧ r ≤ (b.rh:ℝ) ∧ (b.ul:ℝ) ≤ u ∧ u ≤ (b.uh:ℝ)

def clip (b : Box) : Box :=
  { b with ul := max b.ul (0.143213*b.rl-0.027998*76), uh := min b.uh (0.133884*b.rh) }

def price (b : Box) : ℚ :=
  let p := b.ul * max 0 (b.rl-1/2)
  0.0845 + 0.001237*p + 0.000004*(p*max 0 (b.rl-1)) +
    (2:ℚ)^⌊2*b.rl⌋₊ / (2000*(61/41:ℚ)^76)

def cost (b : Box) : ℚ :=
  min (76+0.551314*b.rh+1.652736*b.uh) (40*(1+1/78)*b.rh)

def ends (b : Box) : Bool :=
  decide (b.uh < b.ul) || decide (1 ≤ price b) ||
  decide (Cap79FastMass.fast 40 0 2 (cost b) ≤ price b)

def split (b : Box) : Box × Box :=
  if 4*(b.uh-b.ul) ≤ b.rh-b.rl then
    let mid := (b.rl+b.rh)/2
    ({ b with rh := mid }, { b with rl := mid })
  else
    let mid := (b.ul+b.uh)/2
    ({ b with uh := mid }, { b with ul := mid })

def check : ℕ → Box → Bool
  | 0, b => ends (clip b)
  | k+1, b =>
    let t := clip b
    ends t || (check k (split t).1 && check k (split t).2)

def initial : Box := ⟨0,38,0,0.133884*38⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart : check 19 initial = true := by decide +kernel

/-- Only boxes that actually contain the two statistics can certify the current family. -/
theorem chartSound {r u : ℝ} {goal : Prop} (fit : ∀ b, inside b r u → inside (clip b) r u)
    (finish : ∀ b, 0 ≤ b.rl → 0 ≤ b.ul → inside b r u → ends b = true → goal)
    (k : ℕ) (b : Box) (lo : 0 ≤ b.rl) (ulo : 0 ≤ b.ul)
    (start : inside b r u) (ok : check k b = true) : goal := by
  induction k generalizing b with
  | zero => exact finish (clip b) lo (ulo.trans (le_max_left ..)) (fit b start) ok
  | succ k ih =>
    let t := clip b
    have lt : 0 ≤ t.rl := lo
    have lut : 0 ≤ t.ul := ulo.trans (le_max_left ..)
    have current := fit b start
    change (ends t || (check k (split t).1 && check k (split t).2)) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with last | both
    · exact finish t lt lut current last
    · simp only [Bool.and_eq_true] at both
      obtain ⟨left,right⟩ := both
      obtain ⟨rl,rh,ul,uh⟩ := (current : inside t r u)
      by_cases hr : 4*(t.uh-t.ul) ≤ t.rh-t.rl
      · simp [split,hr] at left right
        by_cases low : r ≤ (((t.rl+t.rh)/2:ℚ):ℝ)
        · exact ih {t with rh := (t.rl+t.rh)/2} lt lut ⟨rl,low,ul,uh⟩ left
        · exact ih {t with rl := (t.rl+t.rh)/2} (by
              change 0 ≤ (t.rl+t.rh)/2
              have e : t.rl ≤ t.rh := by exact_mod_cast rl.trans rh
              linarith only [lt,e]) lut
            ⟨(not_le.mp low).le,rh,ul,uh⟩ right
      · simp [split,hr] at left right
        by_cases low : u ≤ (((t.ul+t.uh)/2:ℚ):ℝ)
        · exact ih {t with uh := (t.ul+t.uh)/2} lt lut ⟨rl,rh,ul,low⟩ left
        · exact ih {t with ul := (t.ul+t.uh)/2} lt (by
              change 0 ≤ (t.ul+t.uh)/2
              have e : t.ul ≤ t.uh := by exact_mod_cast ul.trans uh
              linarith only [lut,e])
            ⟨rl,rh,(not_le.mp low).le,uh⟩ right

private theorem prefixEstimate {I : Type*} [DecidableEq I] (W : Finset I)
    (L : I → Finset (Fin 40)) (width : ∀ i ∈ W, 2 ≤ (L i).card) (c : ℚ)
    (hc : 0 ≤ c) (hc' : (∑ i ∈ W, Cap79Profile.rowCost 40 (L i).card) ≤ (c:ℝ)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤
      (∏ i ∈ W, ((L i).card:ℝ)) * (Cap79FastMass.fast 40 0 2 c : ℝ) := by
  have emp : Cap79Singletons.singles W L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨mem,eq⟩ := mem_filter.mp h
    have := width i mem
    omega
  have prob := Cap79Probability.prob_spec c 40 hc (by decide)
  have pre : (Cap79Probability.prob c 40 : ℝ) ≤
      Real.exp (-(∑ i ∈ W, Cap79Profile.rowCost 40 (L i).card)/40) := by
    exact prob.2.2.trans (Real.exp_le_exp.mpr (by linarith only [hc']))
  have shape := Cap79Scalar.shape 40 0 2 (by decide) (Or.inl rfl) (by decide) (by decide)
  have major := Cap79Reward.major 40 0 2 (by decide) (Or.inl rfl) (by decide) (by decide)
  let K := (univ : Finset (Fin 40))
  have ksize : K.card=40 := by simp [K]
  have h := Cap79Tracked.tracked W ∅ L (empty_subset _) (fun i hi => (by have := width i hi; omega))
    K (by rw [ksize]; decide) (by simp [emp]) 2 (by decide) (by simp)
    (Cap79Probability.prob c 40 : ℝ) ⟨by exact_mod_cast prob.1,by exact_mod_cast prob.2.1⟩
    (by simpa only [ksize,emp,sdiff_empty,Nat.cast_ofNat,Cap79Profile.rowCost,Cap79Mean.logCost] using pre)
    _ shape.1 shape.2.1 (fun k _ => by simpa using major k)
  rw [Cap79FastMass.fast_eq,Cap79Scalar.mass_eq]
  simpa only [ksize,Cap79Prefix.binomial] using h

/-- All overlaps and every positive width profile without a singleton at degree up to 76. -/
theorem zeroSingleton {I : Type*} [DecidableEq I] (W : Finset I) (degree : W.card ≤ 76)
    (L : I → Finset (Fin 40)) (width : ∀ i ∈ W, 2 ≤ (L i).card) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
      (0.0845 + 0.001237*pairs W w (fun i => (L i).card) +
       0.000004*triples W w (fun i => (L i).card) +
       (∏ i ∈ W, (1+2/((L i).card:ℝ)))/(2000*(61/41)^76)) := by
  classical
  let s := fun i => (L i).card
  let r := ∑ i ∈ W, 1/(s i:ℝ)
  let u := ∑ i ∈ W, w (s i)/(s i:ℝ)
  let M := ∏ i ∈ W, (s i:ℝ)
  let reward := ∑ g ∈ starChoices W L, w (missCount g)
  let z := reward/M
  let P := pairs W w s
  let T := triples W w s
  let D := ∏ i ∈ W, (1+2/(s i:ℝ))
  let total := 0.0845+0.001237*P+0.000004*T+D/(2000*(61/41)^76)
  have hs (i) (mem : i ∈ W) : 2 ≤ s i ∧ s i ≤ 41 :=
    ⟨width i mem, (show s i ≤ 40 by simpa [s] using (L i).card_le_univ).trans (by decide)⟩
  have hd : (W.card:ℝ) ≤ 76 := by exact_mod_cast degree
  have positive : 0 < M := prod_pos fun i hi => Nat.cast_pos.mpr (by have := (hs i hi).1; omega)
  have ran := Cap79Profile.profileRange W s hs
  have r0 : 0 ≤ r := sum_nonneg fun i _ => by positivity
  have rb : r ≤ 38 := by linarith only [ran.2.1,hd]
  have u0 : 0 ≤ u := ran.2.2.1
  have ub : u ≤ 0.133884*38 := by linarith only [ran.2.2.2,hd]
  have per (i) (hi : i ∈ W) := widthLines (s i) (width i hi)
    (show s i ≤ 40 by simpa [s] using (L i).card_le_univ)
  have bot := sum_le_sum (fun i hi => (per i hi).1)
  have top := sum_le_sum (fun i hi => (per i hi).2)
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at bot top
  have rl : 0.143213*r-0.027998*76 ≤ u := by dsimp [r,u]; linarith only [bot,hd]
  have ul : u ≤ 0.133884*r := top
  have fit (b : Box) (h : inside b r u) : inside (clip b) r u := by
    obtain ⟨hr,hr',hu,hu'⟩ := h
    refine ⟨hr,hr',?_,?_⟩
    · change ((max b.ul (0.143213*b.rl-0.027998*76):ℚ):ℝ) ≤ u
      push_cast
      exact max_le hu (by linarith only [rl,hr])
    · change u ≤ ((min b.uh (0.133884*b.rh):ℚ):ℝ)
      push_cast
      exact le_min hu' (by linarith only [ul,hr'])
  have floors := pairTripleFloors W s width
  have P0 : 0 ≤ P := (mul_nonneg u0 (le_max_left 0 _)).trans floors.1
  have massEq : ((starChoices W L).card:ℝ)=M := by
    simp only [M,s,starChoices,Fintype.card_piFinset,Nat.cast_prod,univ_eq_attach]
    exact prod_attach W (fun i => ((L i).card:ℝ))
  have unit : z ≤ 1 := (div_le_one positive).mpr <| by
    have h := sum_le_sum (s:=starChoices W L) fun g _ => wLeOne (missCount g)
    simpa only [sum_const,nsmul_eq_mul,mul_one,massEq] using h
  have actualCost := Cap79Profile.prefixCosts W ∅ (empty_subset _) s hs 40 (by decide)
  simp only [sdiff_empty,card_empty,Nat.cast_zero,zero_div,sub_zero,Nat.cast_ofNat] at actualCost
  have finish (b : Box) (br : 0 ≤ b.rl) (bu : 0 ≤ b.ul) (h : inside b r u) (ok : ends b = true) :
      z ≤ total := by
    obtain ⟨hr,hr',hu,hu'⟩ := h
    have br' : 0 ≤ (b.rl:ℝ) := by exact_mod_cast br
    have bu' : 0 ≤ (b.ul:ℝ) := by exact_mod_cast bu
    let p := (b.ul:ℝ)*max 0 ((b.rl:ℝ)-1/2)
    have p0 : 0 ≤ p := mul_nonneg bu' (le_max_left ..)
    have pP : p ≤ P := (mul_le_mul hu (max_le_max_left _ (by linarith only [hr])) (le_max_left ..) u0).trans floors.1
    have pT : p*max 0 ((b.rl:ℝ)-1) ≤ T :=
      (mul_le_mul pP (max_le_max_left _ (by linarith only [hr])) (le_max_left ..) P0).trans floors.2
    have kq := Nat.floor_le (show 0 ≤ (2:ℚ)*b.rl by positivity)
    have kr : (⌊2*b.rl⌋₊:ℝ) ≤ 2*(b.rl:ℝ) := by exact_mod_cast kq
    have kd := productFloor W (fun i => 1/(s i:ℝ)) (fun i hi =>
      ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast width i hi)⟩)
      ⌊2*b.rl⌋₊ (show (⌊2*b.rl⌋₊:ℝ) ≤ 2*r by linarith only [hr,kr])
    have dd : (2:ℝ)^⌊2*b.rl⌋₊ ≤ D := by simpa [D,div_eq_mul_inv] using kd
    have pay : (price b:ℝ) ≤ total := by
      unfold price
      push_cast
      dsimp only [total]
      have dpay := div_le_div_of_nonneg_right dd (show 0 ≤ (2000:ℝ)*(61/41)^76 by positivity)
      dsimp only [p] at pP pT
      linarith only [dpay,pP,pT]
    apply le_trans _ pay
    simp only [ends,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with ((empty | covered) | numerical)
    · have h' : (b.uh:ℝ) < (b.ul:ℝ) := by exact_mod_cast empty
      linarith only [h',hu,hu']
    · exact unit.trans (by exact_mod_cast covered)
    · have cr : 0 ≤ b.rh := by exact_mod_cast br'.trans (hr.trans hr')
      have cu : 0 ≤ b.uh := by exact_mod_cast bu'.trans (hu.trans hu')
      have posCost : 0 ≤ cost b := le_min (by positivity) (by positivity)
      have priceLoad : (∑ i ∈ W, Cap79Profile.rowCost 40 (s i)) ≤ (cost b:ℝ) := by
        unfold cost
        push_cast
        apply le_min
        · change (∑ i ∈ W, Cap79Profile.rowCost 40 (s i)) ≤ 76+0.551314*(b.rh:ℝ)+1.652736*(b.uh:ℝ)
          have hfirst := actualCost.1
          change _ ≤ (W.card:ℝ)+0.551314*r+1.652736*u at hfirst
          linarith only [hfirst,hd,hr',hu']
        · have hsecond := actualCost.2
          change _ ≤ (40:ℝ)*(1+1/(2*(40-1)))*r at hsecond
          linarith only [hsecond,hr']
      have estimate := prefixEstimate W L width (cost b) posCost priceLoad
      have normed : z ≤ (Cap79FastMass.fast 40 0 2 (cost b):ℝ) :=
        (div_le_iff₀ positive).mpr (by change reward ≤ _*M; rw [mul_comm _ M]; exact estimate)
      exact normed.trans (by exact_mod_cast numerical)
  have start : inside initial r u := by simpa [inside,initial] using And.intro r0 ⟨rb,u0,ub⟩
  have done := chartSound fit finish 19 initial (by decide) (by decide) start chart
  have ans := (div_le_iff₀ positive).mp done
  exact ans.trans_eq (mul_comm total M)

theorem targetCost :
    (21214983803/137842000000 + 1/2000 : ℝ) < 0.154408 ∧ (0.154408:ℝ) < 0.15635 := by
  norm_num

end TriangleFreeTransition.Cap77Product
