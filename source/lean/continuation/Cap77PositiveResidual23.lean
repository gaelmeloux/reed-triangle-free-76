import Cap77PositiveMiddles
import Cap77UpperSingleton

namespace TriangleFreeTransition.Cap77PositiveResidual23

open Finset Cap77SingletonLarge Cap77RebalancedGraph

/-- The remaining low-price fibres have local degree 64–75 and either one
or 12–24 singleton rows. The remaining degree-76 fibres have 12–23 singleton rows. -/
theorem cap77OfResidual {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 64 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → (singletonRows U L).card ≤ 24 →
      ((singletonRows U L).card = 1 ∨ 12 ≤ (singletonRows U L).card) →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 12 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 23 →
        Pays U L (price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  apply Cap77PositiveMiddles.cap77OfResidual G tri cap low
  intro U degree L pos mmin mmax
  by_cases exact24 : (singletonRows U L).card = 24
  · exact Cap77UpperSingleton.rawTwentyFour U degree L exact24
  · exact top U degree L pos mmin (by omega)

end TriangleFreeTransition.Cap77PositiveResidual23
