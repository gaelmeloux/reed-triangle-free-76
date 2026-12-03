import Cap79Cover
import Cap79ListProfile

namespace TriangleFreeTransition.Cap79List
open Finset UpperCount PairStar TripleStar Cap79Singletons

variable {I : Type*} [DecidableEq I]

/-- The cap-79 list inequality for all admissible rows, including empty rows
    and repeated colours on singleton rows. -/
theorem cap79ListLaw (W : Finset I) (degree : W.card < 79) (L : I → Finset (Fin 41)) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤ (∏ i ∈ W, ((L i).card:ℝ)) *
      (0.0709+0.001102*pairs W w (fun i => (L i).card)+0.0000325*triples W w (fun i => (L i).card)) := by
  apply Cap79ListRows.fromSmallRows W L
  intro pos small
  have card := (Cap79ListRows.nonsingleInfo W L pos).1
  have pro := Cap79ListProfile.actualProfile W L pos small
  have scalar := Cap79Scalar.cap79Scalar _ (W \ singles W L).card small (by omega) _ _ _ _ _ pro
  have positive : (0:ℝ) < ∏ i ∈ W, ((L i).card:ℝ) := prod_pos (fun i hi => Nat.cast_pos.mpr (pos i hi))
  have bound := (div_le_iff₀ positive).mp scalar
  rwa [mul_comm] at bound

end TriangleFreeTransition.Cap79List
