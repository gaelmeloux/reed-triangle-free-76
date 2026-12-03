import Cap77PositiveLow
import Cap77PositiveTop

namespace TriangleFreeTransition.Cap77PositiveMiddles

open Finset Cap77SingletonLarge Cap77RebalancedGraph

/-- Combining the certified low-degree and small-singleton sectors leaves the
low price only at degrees 64–75 with one or 12–24 singleton rows, and the top
price only at degree 76 with 12–24 singleton rows. -/
theorem cap77OfResidual {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 64 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → (singletonRows U L).card ≤ 24 →
      ((singletonRows U L).card = 1 ∨ 12 ≤ (singletonRows U L).card) →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 12 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 24 →
        Pays U L (price76 U (fun i => (L i).card))) : G.Colorable 40 := by
  apply Cap77PositiveLow.cap77OfPositiveAbove63 G tri cap
  · intro U lower upper L pos mpos mmax
    by_cases few : (singletonRows U L).card ≤ 11
    · by_cases two : 2 ≤ (singletonRows U L).card
      · exact Cap77PositiveTop.rawLowFew U upper L pos two few
      · exact low U lower upper L pos mmax (Or.inl (by omega))
    · exact low U lower upper L pos mmax (Or.inr (by omega))
  · intro U degree L pos mpos mmax
    by_cases few : (singletonRows U L).card ≤ 11
    · exact Cap77PositiveTop.rawTopFew U degree L pos mpos few
    · exact top U degree L pos (by omega) mmax

end TriangleFreeTransition.Cap77PositiveMiddles
