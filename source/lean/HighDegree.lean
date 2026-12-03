import DeletionBound
import Threshold

namespace TriangleFreeTransition
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A cap formulation also covering the even degrees 192 and 194. -/
theorem reedAtCap (D : ℕ) (large : 196 ≤ D ∨ 192 ≤ D ∧ D % 2 = 0)
    (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ D) : G.Colorable (D/2 + 2) := by
  classical
  obtain ⟨growth,last⟩ := thresholdBudget D large
  have pos := (colourCountCriterion G (Fin (D/2+2)) tri D cap
    (t := 19/8) (l := 33/5) (by norm_num) (by norm_num) (by simpa using growth)
    (by simpa using last) univ).1
  obtain ⟨f,hf⟩ := card_pos.mp pos
  exact ⟨SimpleGraph.Coloring.mk f (fun {x y} e => ((mem_states G).mp hf).2 x (mem_univ _) y (mem_univ _) e)⟩

/-- Standard graph-theoretic endpoint. For natural d, floor(d/2)+2 = ceil((d+3)/2). -/
theorem reedAtLargeMaximum (tri : G.CliqueFree 3) (large : 196 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree/2+2 : ℕ) :=
  (reedAtCap G _ (Or.inl large) tri (fun v => G.degree_le_maxDegree v)).chromaticNumber_le

end TriangleFreeTransition
