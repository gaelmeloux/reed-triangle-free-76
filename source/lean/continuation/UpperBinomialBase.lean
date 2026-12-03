import Mathlib.Tactic

namespace TriangleFreeTransition.UpperBinomial

/-- Expected test of the initial count plus independent Bernoulli successes. -/
noncomputable def bernoulli : List ℝ → (ℕ → ℝ) → ℕ → ℝ
  | [], φ, k => φ k
  | a :: p, φ, k => (1-a) * bernoulli p φ k + a * bernoulli p φ (k+1)

end TriangleFreeTransition.UpperBinomial
