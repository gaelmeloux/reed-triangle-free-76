import UpperGraphFit
import UpperBinomial
import PositiveListLaw
import PositiveMarkStar

namespace TriangleFreeTransition.UpperCount
open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The scalar inequalities needed at the maximum and the strictly smaller degrees. -/
structure DegreeBudgets (q D : ℕ) : Prop where
  full : ∀ d ≤ D, 0 < (1+growthTime)*q - d - d/activity*(growthCost+(growthTime-growthCost)*markBound)
  growth : ∀ d < D, Real.exp growthTime*activity ≤
    (1+growthTime)*q - d - d/activity*(growthCost+(growthTime-growthCost)*markBound)
  moment : ∀ d < D, prefactor * Real.exp (-rate*((1+momentTime)*q-d)) * mixture d ≤ markBound

/-- The graph induction uses the full degree only to find one extension. -/
theorem colourableFromCoupon [DecidableEq V] (q D : ℕ) (hq : 0 < q) (tri : G.CliqueFree 3)
    (cap : ∀ j, G.degree j ≤ D) (budgets : DegreeBudgets q D)
    (coupon : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (∑ g ∈ starChoices W L, w (missCount g)) ≤
        (∏ i ∈ W, ((L i).card : ℝ)) * prefactor *
          Real.exp (-gamma * (∑ a, ∏ i ∈ W, avoidCoupon (L i) a))) : G.Colorable q := by
  classical
  let A (d : ℕ) : ℝ := (1+growthTime)*q-d
  let B (d : ℕ) : ℝ := prefactor * Real.exp (-rate*((1+momentTime)*q-d))
  apply PositiveMark.colourableOfLaws G q D hq tri cap w wNonneg wLeOne
    activity markBound (Real.exp growthTime) growthCost (growthTime-growthCost)
    smallCost (maxCost-smallCost) A B (by norm_num [activity]) (by norm_num [markBound])
    (Real.exp_pos _) (by norm_num [growthCost]) (by norm_num [growthTime,growthCost])
    (by norm_num [smallCost]) (by norm_num [smallCost,maxCost]) (fun _ => by dsimp [B,prefactor]; positivity)
  · intro W L
    simpa only [A,Fintype.card_fin] using PositiveMark.meanLaw charge chargeNonneg chargeOne
      chargeSurvival W L w growthTime growthCost (growthTime-growthCost)
      (by norm_num [growthTime]) growthEnvelope
  · intro W L
    simpa only [B,Fintype.card_fin] using PositiveMark.weightedLaw charge chargeNonneg chargeOne
      chargeSurvival W L w momentTime rate gamma smallCost (maxCost-smallCost) prefactor
      (by norm_num [momentTime]) (by norm_num [rate]) (by norm_num [prefactor]) rateTime
      momentEnvelope (coupon W L)
  · intro d hd
    simpa only [A, div_eq_mul_inv, one_mul] using budgets.full d hd
  · intro d hd
    simpa only [A, div_eq_mul_inv, one_mul] using budgets.growth d hd
  · intro d hd
    have h := budgets.moment d hd
    norm_num [B, mixture, activity, smallCost, maxCost, prefactor, rate, momentTime, markBound] at h ⊢
    exact h

/-- A uniform bound on the binomial polynomial closes the capped graph induction. -/
theorem colourableFromBinomial [DecidableEq V] (q D : ℕ) (hq : 0 < q) (hq44 : q ≤ 44)
    (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ D) (budgets : DegreeBudgets q D)
    (envelope : ∀ A : ℝ, 0 ≤ A → A ≤ 44 → (∑ j ∈ range 45,
        (Nat.choose 44 j : ℝ)*(A/44)^j*(1-A/44)^(44-j)*phi j) ≤ prefactor * Real.exp (-gamma*A)) :
    G.Colorable q := by
  classical
  apply colourableFromCoupon G q D hq tri cap budgets
  intro W L
  let A : ℝ := ∑ c, ∏ i ∈ W, avoidCoupon (L i) c
  have bounds (i : V) (c : Fin q) : 0 ≤ avoidCoupon (L i) c ∧ avoidCoupon (L i) c ≤ 1 := by
    unfold avoidCoupon
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)⟩
  have h0 : 0 ≤ A := sum_nonneg (fun c _ => prod_nonneg (fun i _ => (bounds i c).1))
  have h1 : A ≤ 44 := by
    dsimp only [A]
    exact (sum_le_sum (s := (univ : Finset (Fin q))) (g := fun _ => (1:ℝ))
      (fun c _ => prod_le_one₀ (fun i _ => (bounds i c).1) (fun i _ => (bounds i c).2))).trans (by simpa using (show (q:ℝ) ≤ 44 by exact_mod_cast hq44))
  have major := sum_le_sum (s := starChoices W L) (fun g _ => wLePhi (missCount g))
  have bin := UpperBinomial.starConvexPadded W L phi phiConvex 44 hq44 (by decide)
  have env := envelope A h0 h1
  simpa only [mul_assoc] using major.trans (bin.trans (mul_le_mul_of_nonneg_left env
    (prod_nonneg (fun i (_ : i ∈ W) => (Nat.cast_nonneg (L i).card : (0:ℝ) ≤ _)))))

end TriangleFreeTransition.UpperCount
