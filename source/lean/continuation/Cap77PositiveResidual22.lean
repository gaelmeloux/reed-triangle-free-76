import Cap77PositiveResidualLow64
import Cap77UpperSingletonChart23

namespace TriangleFreeTransition.Cap77PositiveResidual22

open Finset Cap77SingletonLarge Cap77RebalancedGraph

/-- At degree 65 the low price is still needed for one or 23 singleton rows.
At degrees 66–75 it is needed for one or 12–23 singleton rows. The degree-76
price is needed for 12–22 singleton rows. -/
theorem cap77OfResidual {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 65 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) →
      ((singletonRows U L).card = 1 ∨ (singletonRows U L).card = 23 ∨
        (66 ≤ U.card ∧ 12 ≤ (singletonRows U L).card ∧ (singletonRows U L).card ≤ 22)) →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 12 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 22 →
        Pays U L (price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  apply Cap77PositiveResidualLow64.cap77OfResidual G tri cap low
  intro U degree L pos mmin mmax
  by_cases exact23 : (singletonRows U L).card = 23
  · exact Cap77UpperSingletonChart23.rawTwentyThree U degree L exact23
  · exact top U degree L pos mmin (by omega)

end TriangleFreeTransition.Cap77PositiveResidual22
