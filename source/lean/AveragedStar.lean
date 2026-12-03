import MarkedStarGraph

namespace TriangleFreeTransition
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Inhabited C]
variable (G : SimpleGraph V)
variable (R U : Finset V) (v : V) (apart : Disjoint R U)
  (ind : ∀ i ∈ U, ∀ j ∈ U, ¬G.Adj i j)
  (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i)

include apart ind nbr in
/-- Average a conditional coupon lower bound over the correctly weighted exteriors. -/
theorem averageStarLower (A E : ℝ) (charge : ℕ → ℝ)
    (law : ∀ L : V → Finset C, (A - ∑ i ∈ U, charge (L i).card) *
      (∏ i ∈ U, ((L i).card : ℝ)) ≤ E * ∑ g ∈ starChoices U L, (missCount g : ℝ)) :
    A * number G C (R ∪ U) -
      (∑ h ∈ states (C := C) G (R ∪ U), ∑ i ∈ U, charge (available G (R ∪ U) h i).card) ≤
      E * ∑ h ∈ states (C := C) G (R ∪ U), ((available G (R ∪ U) h v).card : ℝ) := by
  classical
  have lists := independentListWeight (C := C) G R U apart ind
    (fun s => A - ∑ i : U, charge (s i))
  have reindex (Y : Finset V) (f : V → C) :
      (∑ i : U, charge (available G Y f i).card) = ∑ i ∈ U, charge (available G Y f i).card :=
    sum_coe_sort U (fun i => charge (available G Y f i).card)
  simp_rw [reindex] at lists
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at lists
  rw [rootObservable (C := C) G R U v apart ind nbr (fun n => (n : ℝ)),mul_sum]
  rw [mul_comm A]
  change (↑(states (C := C) G (R ∪ U)).card : ℝ) * A - _ ≤ _
  rw [lists]
  apply sum_le_sum
  intro f _
  rw [mul_comm]
  exact law (available G R f)

include apart ind nbr in
/-- Average an upper bound which is a product of functions of the neighbour list sizes. -/
theorem averageStarUpper (A x : ℝ) (factor : ℕ → ℝ)
    (law : ∀ L : V → Finset C, (∑ g ∈ starChoices U L, x ^ missCount g) ≤ A *
      ((∏ i ∈ U, ((L i).card : ℝ)) * ∏ i ∈ U, factor (L i).card)) :
    (∑ h ∈ states (C := C) G (R ∪ U), x ^ (available G (R ∪ U) h v).card) ≤
      A * ∑ h ∈ states (C := C) G (R ∪ U), ∏ i ∈ U, factor (available G (R ∪ U) h i).card := by
  classical
  have lists := independentListWeight (C := C) G R U apart ind (fun s => ∏ i : U, factor (s i))
  have reindex (Y : Finset V) (f : V → C) :
      (∏ i : U, factor (available G Y f i).card) = ∏ i ∈ U, factor (available G Y f i).card :=
    prod_coe_sort U (fun i => factor (available G Y f i).card)
  simp_rw [reindex] at lists
  rw [rootObservable (C := C) G R U v apart ind nbr (fun n => x ^ n),lists,mul_sum]
  exact sum_le_sum (fun f _ => law (available G R f))

theorem colouringsByAvailable (S : Finset V) (v : V) (vs : v ∈ S) :
    (number G C S : ℝ) =
      ∑ h ∈ states (C := C) G (S.erase v), ((available G (S.erase v) h v).card : ℝ) := by
  have h := number_union_independent (C := C) G (S.erase v) {v} (by simp)
    (fun _ hi _ hj => by simp only [mem_singleton] at hi hj; subst_vars; simp)
  rw [union_singleton,insert_erase vs] at h
  simpa only [prod_singleton,Nat.cast_sum] using congrArg Nat.cast (α := ℕ) (β := ℝ) h

end TriangleFreeTransition
