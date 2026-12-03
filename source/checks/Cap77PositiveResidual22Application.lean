import Cap77PositiveResidual22
open TriangleFreeTransition Finset
open Cap77RebalancedGraph Cap77SingletonLarge

private abbrev NeededLow (V : Type) [DecidableEq V] :=
  ∀ (U : Finset V), 65 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) →
      ((singletonRows U L).card = 1 ∨ (singletonRows U L).card = 23 ∨
        (66 ≤ U.card ∧ 12 ≤ (singletonRows U L).card ∧ (singletonRows U L).card ≤ 22)) →
        Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057)

private abbrev NeededTop (V : Type) [DecidableEq V] :=
  ∀ (U : Finset V), U.card = 76 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → 12 ≤ (singletonRows U L).card → (singletonRows U L).card ≤ 22 →
        Pays U L (price76 U (fun i => (L i).card))

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : NeededLow V) (top : NeededTop V) : G.Colorable 40 :=
  Cap77PositiveResidual22.cap77OfResidual G tri cap low top
