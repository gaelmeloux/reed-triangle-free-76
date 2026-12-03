import UpperGraph
import UpperEnvelope
import DeltaReed

namespace TriangleFreeTransition.UpperCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every finite simple triangle-free graph of maximum degree at most 85 admits 44 colours. -/
theorem cap85 (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 85) : G.Colorable 44 := by
  classical
  exact colourableFromBinomial G 44 85 (by decide) (by decide) tri cap
    ⟨fullBudget, growthBudget, momentBudget⟩ UpperEnvelope.binomialEnvelope

/-- The same list mark with one zero-padded binomial coordinate gives 43 colours at cap 82. -/
theorem cap82 (tri : G.CliqueFree 3) (cap : ∀ j, G.degree j ≤ 82) : G.Colorable 43 := by
  classical
  exact colourableFromBinomial G 43 82 (by decide) (by decide) tri cap
    ⟨fullBudget43, growthBudget43, momentBudget43⟩ UpperEnvelope.binomialEnvelope

/-- Combining degree 85 with the earlier endpoints gives every maximum degree at least 84. -/
theorem reedAtCap (D : ℕ) (large : 84 ≤ D) (tri : G.CliqueFree 3)
    (cap : ∀ v, G.degree v ≤ D) : G.Colorable (D/2+2) := by
  by_cases h : 85 = D
  · subst D
    exact cap85 G tri cap
  · exact DeltaCount.reedPositiveCap G D (by omega) tri cap

theorem reedAtMaximum (tri : G.CliqueFree 3) (large : 84 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree/2+2 : ℕ) :=
  (reedAtCap G _ large tri (fun v => G.degree_le_maxDegree v)).chromaticNumber_le

theorem full_iff_odd_caps_below85 : FullTriangleFreeReed.{u} ↔ ∀ r < 42, Cap.{u} (2*r+1) := by
  rw [DeltaCount.full_iff_odd_caps_positive]
  constructor
  · exact fun all r hr => all r (by omega)
  · intro small r hr V _ H _ tri cap
    by_cases h : r < 42
    · exact small r h H tri cap
    · exact (reedAtCap H _ (by omega) tri cap).chromaticNumber_le

end TriangleFreeTransition.UpperCount
