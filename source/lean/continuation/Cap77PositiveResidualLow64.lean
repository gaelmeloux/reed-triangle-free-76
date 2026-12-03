import Cap77PositiveResidual23
import Cap77PositiveLow64

namespace TriangleFreeTransition.Cap77PositiveResidualLow64

open Finset Cap77SingletonLarge Cap77RebalancedGraph

/-- At degree 65 the low price is still needed for one or 23 singleton rows.
At degrees 66–75 it is needed for one or 12–23 singleton rows. The degree-76
price is needed for 12–23 singleton rows. -/
theorem cap77OfResidual {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 65 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) →
      ((singletonRows U L).card = 1 ∨ (singletonRows U L).card = 23 ∨
        (66 ≤ U.card ∧ 12 ≤ (singletonRows U L).card ∧ (singletonRows U L).card ≤ 22)) →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 12 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 23 →
        Pays U L (price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  apply Cap77PositiveResidual23.cap77OfResidual G tri cap ?_ top
  intro U _ dmax L pos mmax mcase
  let m := (singletonRows U L).card
  change m ≤ 24 at mmax
  change m = 1 ∨ 12 ≤ m at mcase
  have one : 1 ≤ m := by omega
  by_cases twentyFour : m = 24
  · exact Cap77PositiveLow64.rawTwentyFour U L pos twentyFour
  · by_cases middle : 2 ≤ m ∧ m ≤ 22
    · by_cases enough : U.card ≤ 65
      · have degree : U.card ≤ (if 2 ≤ m ∧ m ≤ 22 then 65 else 64) := by simpa [middle] using enough
        exact Cap77PositiveLow64.rawMiddle65Selected U L degree pos one mmax
      · exact low U (by omega) dmax L pos (Or.inr (Or.inr ⟨by omega,by omega,middle.2⟩))
    · by_cases enough : U.card ≤ 64
      · have degree : U.card ≤ (if 2 ≤ m ∧ m ≤ 22 then 65 else 64) := by simpa [middle] using enough
        exact Cap77PositiveLow64.rawMiddle65Selected U L degree pos one mmax
      · have edge : m = 1 ∨ m = 23 := by omega
        exact low U (by omega) dmax L pos (edge.imp_right Or.inl)

end TriangleFreeTransition.Cap77PositiveResidualLow64
