import Mathlib

namespace TriangleFreeTransition
open Finset

/-- The choices at an independent neighbourhood, indexed by its members. -/
noncomputable def starChoices {I C : Type*} [DecidableEq I] [DecidableEq C]
    (U : Finset I) (L : I → Finset C) : Finset (U → C) :=
  Fintype.piFinset fun u : U => L u

/-- The number of palette colours absent from a neighbour assignment. -/
noncomputable def missCount {J C : Type*} [Fintype J] [Fintype C] [DecidableEq C]
    (g : J → C) : ℕ := (univ \ univ.image g).card

end TriangleFreeTransition
