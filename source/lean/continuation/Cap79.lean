import Cap81TripleStar
import Cap79List
import Upper83Lists
import PositiveListLaw
import UpperGraphFit

namespace TriangleFreeTransition.Cap79

open Finset UpperCount PairStar TripleStar

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Numerical closure of the pair/triple induction for the four-deferred-row list law. -/
theorem cap79OfListLaw [DecidableEq V] (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 79)
    (lists : ∀ W : Finset V, W.card < 79 → ∀ L : V → Finset (Fin 41),
      (∑ f ∈ starChoices W L, w (missCount f)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
        (0.0709+0.001102*pairs W w (fun i => (L i).card) +
          0.0000325*triples W w (fun i => (L i).card))) : G.Colorable 41 := by
  apply colourableOfPairsTriples G 41 79 (by decide) tri cap w wNonneg wLeOne
    4.1 0.182 (Real.exp growthTime) growthCost (growthTime-growthCost) 0.0709 0.001102 0.0000325
    (fun d => (1+growthTime)*41-d) (by norm_num) (by norm_num) (Real.exp_pos _)
    (by norm_num [growthCost]) (by norm_num [growthTime,growthCost]) (by norm_num) (by norm_num)
  · intro W L
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using PositiveMark.meanLaw charge chargeNonneg chargeOne
      chargeSurvival W L w growthTime growthCost (growthTime-growthCost)
      (by norm_num [growthTime]) growthEnvelope
  · exact lists
  · intro d hd
    have le : (d:ℝ) ≤ 79 := by exact_mod_cast hd
    dsimp only [growthTime,growthCost]
    linarith only [le]
  · intro d hd
    have le : (d:ℝ) ≤ 78 := by exact_mod_cast (show d ≤ 78 by omega)
    have ex := Upper83Lists.expGrowthUpper
    dsimp only [growthTime,growthCost] at ex ⊢
    linarith only [le,ex]
  · norm_num

/-- Every finite simple triangle-free graph of maximum degree at most 79 has a proper 41-colouring. -/
theorem cap79 (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 79) : G.Colorable 41 := by
  classical
  exact cap79OfListLaw G tri cap Cap79List.cap79ListLaw

end TriangleFreeTransition.Cap79
