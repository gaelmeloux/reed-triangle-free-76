import Cap79ListRows
import Cap79Profile
import Cap79Reward

namespace TriangleFreeTransition.Cap79ListProfile
open Finset UpperCount PairStar TripleStar Cap79Singletons Cap79ListRows

variable {I : Type*} [DecidableEq I]

private theorem originalMark (k : ℕ) (hk : 2 ≤ k) : (Cap79Scalar.wq k : ℝ) = w k := by
  rw [Cap79Reward.wq_eq_wMono]
  simp [Cap79Tracked.wMono,show k ≠ 0 by omega]

/-- All inputs to the scalar certificate come from this one finite family of positive lists. -/
theorem actualProfile (W : Finset I) (L : I → Finset (Fin 41))
    (pos : ∀ i ∈ W, 0 < (L i).card) (small : (singles W L).card < 24) :
    let B := singles W L
    let N := W \ B
    let s := fun i => (L i).card
    let r := ∑ i ∈ N, 1/(s i:ℝ)
    let u := ∑ i ∈ N, w (s i)/(s i:ℝ)
    let M := ∏ i ∈ W, (s i:ℝ)
    let Z := ∑ g ∈ starChoices W L, w (missCount g)
    Cap79Scalar.Profile B.card N.card r u (pairs W w s) (triples W w s) (Z/M) := by
  let B := singles W L
  let N := W \ B
  let s := fun i => (L i).card
  let r := ∑ i ∈ N, 1/(s i:ℝ)
  let u := ∑ i ∈ N, w (s i)/(s i:ℝ)
  let n := 41-B.card
  let M := ∏ i ∈ W, (s i:ℝ)
  let Z := ∑ g ∈ starChoices W L, w (missCount g)
  change Cap79Scalar.Profile B.card N.card r u (pairs W w s) (triples W w s) (Z/M)
  have hs : ∀ i ∈ N, 2 ≤ s i ∧ s i ≤ 41 := (nonsingleInfo W L pos).2
  have space := Cap79Profile.profileRange N s hs
  have floors := Cap79Profile.momentFloors W s pos
  have Mpos : 0 < M := prod_pos (fun i hi => Nat.cast_pos.mpr (pos i hi))
  have smallB : B.card < 24 := small
  have hn : 2 ≤ n := by dsimp [n]; omega
  have nq : n ≤ 41 := Nat.sub_le ..
  obtain ⟨K, klen, away⟩ := trackedPalette W L
  change K.card = n at klen
  refine ⟨space.1,space.2.1,space.2.2.1,?_,?_,?_,floors.1,floors.2,?_,?_⟩
  · simpa only [mul_comm (0.133884:ℝ)] using space.2.2.2
  · intro v hv
    apply Cap79Profile.sumLowerLine N s hs
    intro k h₂ hq
    rw [← originalMark k h₂]
    have casted : ((v.1*(1/(k:ℚ))+v.2:ℚ):ℝ) ≤ ((Cap79Scalar.wq k/k:ℚ):ℝ) := by
      exact_mod_cast (Cap79Scalar.rowLines k h₂ hq).1 v hv
    push_cast at casted
    exact casted
  · apply Cap79Profile.sumUpperLine N s hs
    intro k h₂ hq
    rw [← originalMark k h₂]
    have casted : ((Cap79Scalar.wq k/k:ℚ):ℝ) ≤ (((Cap79Scalar.segment 41 2).1*(1/(k:ℚ))+
        (Cap79Scalar.segment 41 2).2:ℚ):ℝ) := by exact_mod_cast (Cap79Scalar.rowLines k h₂ hq).2
    push_cast at casted
    exact casted
  · exact (div_le_one Mpos).mpr (unitBound W L)
  · intro h v route hv vq a a0 a1 survival
    obtain ⟨D,sub,size,wide⟩ : ∃ D ⊆ N, D.card = h ∧ ∀ i ∈ D, v ≤ s i := by
      rcases route with zero | ⟨four,enough,room⟩
      · exact ⟨∅, empty_subset _,by simp [zero],by simp⟩
      · obtain ⟨D,sub,size,wide⟩ := Cap79Profile.fourWide N s v hs hv vq enough room
        exact ⟨D,sub,size.trans four.symm,wide⟩
    have hcases : h = 0 ∨ h = 4 := route.imp_right And.left
    have cost := Cap79Profile.prefixCosts N D sub s hs n hn
    have cardPre : (((N \ D).card:ℕ):ℝ) = N.card-h := by
      rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),size]
    have budget : (∑ i ∈ N \ D, Cap79Profile.rowCost n (s i)) ≤ Cap79Scalar.loss n N.card h r u := by
      apply le_min
      · simpa only [cardPre,size,r,u] using cost.1
      · simpa only [size,r] using cost.2
    have pre : (a:ℝ) ≤ Real.exp (-(∑ i ∈ (W \ singles W L) \ D,
        ((min (L i).card K.card:ℕ):ℝ)*Cap79Mean.logCost (L i).card)/K.card) := by
      rw [klen]
      apply survival.trans
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact neg_le_neg budget
    have sh := Cap79Scalar.shape n h v nq hcases hv vq
    have dom (k : ℕ) (_ : k ≤ 41) : ((Cap79Suffix.step v)^[D.card] Cap79Tracked.wMono) k ≤
        (Cap79Scalar.reward n h v k:ℝ) := by
      rw [size]
      exact Cap79Reward.major n h v nq hcases hv vq k
    have comparison := Cap79Tracked.tracked W D L (sub.trans sdiff_subset) pos K
      (by rw [klen]; omega) away v (by omega) wide (a:ℝ)
      ⟨by exact_mod_cast a0, by exact_mod_cast a1⟩ pre _ sh.1 sh.2.1 dom
    change Z/M ≤ (Cap79Scalar.mass n h v a:ℝ)
    apply (div_le_iff₀ Mpos).mpr
    rw [mul_comm (Cap79Scalar.mass n h v a:ℝ), Cap79Scalar.mass_eq]
    simpa only [klen, Cap79Prefix.binomial] using comparison

end TriangleFreeTransition.Cap79ListProfile
