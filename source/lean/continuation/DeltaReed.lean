import DeltaDistributionEnvelope
import DeltaCouponBridge
import PositiveListLaw
import PositiveMarkStar
import Frontier

namespace TriangleFreeTransition.DeltaCount
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem ofCouponEstimate [DecidableEq V] (q D : ℕ) (hq : 0 < q)
    (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ D)
    (range : (45 ≤ q ∧ D+3 ≤ 2*q) ∨ (q=44 ∧ D≤84))
    (coupon : ∀ (W : Finset V) (L : V → Finset (Fin q)),
      (∑ g ∈ starChoices W L, mark (missCount g)) ≤
      (∏ i ∈ W, ((L i).card : ℝ)) * prefactor *
        Real.exp (-(11/16)*(∑ a, ∏ i ∈ W, avoidCoupon (L i) a))) : G.Colorable q := by
  classical
  let A (d : ℕ) : ℝ := (1+growthTime)*q-d
  let B (d : ℕ) : ℝ := prefactor*Real.exp (-rate*((1+momentTime)*q-d))
  apply PositiveMark.colourableOfLaws G q D hq tri cap mark markNonneg markLeOne
    activity markBound (Real.exp growthTime) growthCost (growthTime-growthCost)
    smallCost (maxCost-smallCost) A B (by norm_num [activity]) (by norm_num [markBound])
    (Real.exp_pos _) (by norm_num [growthCost]) (by norm_num [growthCost,growthTime])
    (by norm_num [smallCost]) (by norm_num [smallCost,maxCost]) (fun _ => by dsimp [B,prefactor]; positivity)
  · intro W L
    simpa only [Fintype.card_fin, A] using PositiveMark.meanLaw charge chargeNonneg chargeOne
      chargeSurvival W L mark growthTime growthCost (growthTime-growthCost) (by norm_num [growthTime]) growthEnvelope
  · intro W L
    simpa only [Fintype.card_fin, B] using PositiveMark.weightedLaw charge chargeNonneg chargeOne
      chargeSurvival W L mark momentTime rate (11/16) smallCost (maxCost-smallCost) prefactor
      (by norm_num [momentTime]) (by norm_num [rate]) (by norm_num [prefactor]) rateTime
      momentEnvelope (coupon W L)
  · intro d hd
    simpa only [A, div_eq_mul_inv, one_mul] using fullBudget q d (by omega)
  · intro d hd
    simpa only [A, div_eq_mul_inv, one_mul] using growthBudget q d (by omega)
  · intro d hd
    have h := momentBudget q d (by omega)
    norm_num [B,mixture,activity,smallCost,maxCost,prefactor,rate,momentTime,markBound] at h ⊢
    exact h

/-- Ordinary fixed-palette theorem; the graph has arbitrary finite order. -/
theorem colourableFromPositiveMark (q D : ℕ) (hq : 0 < q) (tri : G.CliqueFree 3)
    (cap : ∀ j, G.degree j ≤ D) (range : (45 ≤ q ∧ D+3 ≤ 2*q) ∨ (q=44 ∧ D≤84)) :
    G.Colorable q := by
  classical
  apply ofCouponEstimate G q D hq tri cap range
  intro W L
  simpa only [mark,mul_assoc] using couponWithMean W L

theorem reedPositiveCap (D : ℕ) (large : 86 ≤ D ∨ D = 84)
    (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ D) : G.Colorable (D/2+2) :=
  colourableFromPositiveMark G _ D (by omega) tri cap (by omega)

theorem reedPositiveMaximum (tri : G.CliqueFree 3) (large : 86 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree/2+2 : ℕ) :=
  (reedPositiveCap G _ (Or.inl large) tri (fun v => G.degree_le_maxDegree v)).chromaticNumber_le

theorem full_iff_odd_caps_positive : FullTriangleFreeReed.{u} ↔ ∀ r < 43, Cap.{u} (2*r+1) := by
  rw [full_iff_odd_caps]
  constructor
  · exact fun all r hr => all r (by omega)
  · intro small r hr V _ H _ tri cap
    by_cases h : r < 43
    · exact small r h H tri cap
    · exact (reedPositiveCap H (2*r+1) (Or.inl (by omega)) tri cap).chromaticNumber_le

end TriangleFreeTransition.DeltaCount
