import Mathlib
import Cap83DualStar
import PositiveListLaw
import UpperGraphFit
import Upper83Lists
import UpperGraphEndpoint

namespace TriangleFreeTransition.Cap83
open Finset UpperCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two raw list laws imply a 43-colouring at cap 83, including at full degree. -/
theorem cap83FromPairLaw [DecidableEq V] (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 83)
    (law : ∀ (W : Finset V), W.card < 83 → ∀ L : V → Finset (Fin 43),
      (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card : ℝ)) *
        (0.056 + (1/500) * PairStar.pairs W w (fun i => (L i).card))) : G.Colorable 43 := by
  classical
  apply PairStar.colourableOfPairs G 43 83 (by decide) tri cap w wNonneg wLeOne
    4.4 0.181 (Real.exp growthTime) growthCost (growthTime-growthCost) 0.056 (1/500)
    (fun d => (1+growthTime)*43-d) (by norm_num) (by norm_num) (Real.exp_pos _)
    (by norm_num [growthCost]) (by norm_num [growthTime,growthCost]) (by norm_num)
  · intro W L
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using PositiveMark.meanLaw charge chargeNonneg chargeOne
      chargeSurvival W L w growthTime growthCost (growthTime-growthCost)
      (by norm_num [growthTime]) growthEnvelope
  · exact law
  · intro d hd
    have b : (d : ℝ) ≤ 83 := by exact_mod_cast hd
    dsimp only [growthTime,growthCost]
    linarith only [b]
  · intro d hd
    have b : (d : ℝ) ≤ 82 := by exact_mod_cast (show d ≤ 82 by omega)
    have ex := Upper83Lists.expGrowthUpper
    dsimp only [growthTime,growthCost] at ex ⊢
    linarith only [b,ex]
  · norm_num

/-- Ordinary 43-colourability at maximum degree at most 83, with unrestricted order. -/
theorem cap83 (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 83) : G.Colorable 43 := by
  classical
  exact cap83FromPairLaw G tri cap Upper83Lists.cap83ListLaw

/-- The new and earlier counting bounds cover every actual maximum degree from 82 on. -/
theorem reedAtCap (D : ℕ) (large : 82 ≤ D) (tri : G.CliqueFree 3)
    (cap : ∀ v, G.degree v ≤ D) : G.Colorable (D/2+2) := by
  by_cases old : 84 ≤ D
  · exact UpperCount.reedAtCap G D old tri cap
  · have pal : D/2+2 = 43 := by omega
    rw [pal]
    exact cap83 G tri (fun v => (cap v).trans (by omega))

theorem reedAtMaximum (tri : G.CliqueFree 3) (large : 82 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree/2+2 : ℕ) :=
  (reedAtCap G _ large tri (fun v => G.degree_le_maxDegree v)).chromaticNumber_le

theorem full_iff_odd_caps_below83 : FullTriangleFreeReed.{u} ↔ ∀ r < 41, Cap.{u} (2*r+1) := by
  rw [UpperCount.full_iff_odd_caps_below85]
  constructor
  · exact fun all r hr => all r (by omega)
  · intro small r hr V _ H _ tri cap
    by_cases h : r < 41
    · exact small r h H tri cap
    · exact (reedAtCap H _ (by omega) tri cap).chromaticNumber_le

end TriangleFreeTransition.Cap83
