import HighDegree

namespace TriangleFreeTransition
universe u

/-- A degree *cap* includes all smaller degrees with this fixed palette. -/
def Cap (d : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → (∀ v, G.degree v ≤ d) → G.chromaticNumber ≤ (d/2+2 : ℕ)

def FullTriangleFreeReed : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → G.chromaticNumber ≤ (G.maxDegree/2+2 : ℕ)

/-- No bound on the number of vertices in any cap problem. -/
theorem full_iff_odd_caps : FullTriangleFreeReed.{u} ↔ ∀ r < 98, Cap.{u} (2*r+1) := by
  constructor
  · intro full r _ V _ G _ tri bound
    have d := G.maxDegree_le_of_forall_degree_le _ bound
    apply (full G tri).trans
    exact_mod_cast (show G.maxDegree / 2 + 2 ≤ (2*r+1)/2+2 by omega)
  · intro small V _ G _ tri
    by_cases h : 196 ≤ G.maxDegree
    · exact reedAtLargeMaximum G tri h
    let r := G.maxDegree/2
    have hr : r < 98 := by dsimp [r]; omega
    have cap : ∀ v, G.degree v ≤ 2*r+1 := by
      intro v
      have := G.degree_le_maxDegree v
      dsimp [r]; omega
    have out := small r hr G tri cap
    have eq : (2*r+1)/2+2 = G.maxDegree/2+2 := by dsimp [r]; omega
    simpa only [eq] using out

end TriangleFreeTransition
