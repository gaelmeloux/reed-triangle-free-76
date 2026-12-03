import Mathlib

namespace TriangleFreeTransition.Cap77RowBalance

open Polynomial Finset
open scoped Polynomial

private theorem allPositive {ι : Type*} (s : Multiset ι) (g : ι → ℝ)
    (positive : ∀ x ∈ s, 0 < g x) (present : 0 < s.card) : 0 < (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at present
  | cons a s ih =>
    have ha := positive a (by simp)
    rw [Multiset.map_cons,Multiset.sum_cons]
    by_cases h : s = 0
    · simpa [h] using ha
    · have hs : 0 < s.card := Multiset.card_pos.mpr h
      exact add_pos ha (ih (fun x hx => positive x (by simp [hx])) hs)

/-- Rolle's multiplicity count gives all roots of the derivative. Its logarithmic
    derivative excludes roots on either side of the interval of parameters. -/
theorem derivativeParameters (f : ℝ[X]) (hf : f.Splits) (hn : 0 < f.natDegree)
    (params : ∀ x ∈ f.roots, 0 ≤ x ∧ x ≤ 1) :
    f.derivative.Splits ∧ f.derivative.roots.card = f.natDegree-1 ∧
      ∀ x ∈ f.derivative.roots, 0 ≤ x ∧ x ≤ 1 := by
  have card := f.card_roots_le_derivative
  rw [←hf.natDegree_eq_card_roots] at card
  have upper := f.derivative.card_roots'
  rw [Polynomial.natDegree_derivative] at upper
  have count : f.derivative.roots.card = f.natDegree-1 := by omega
  refine ⟨Polynomial.splits_iff_card_roots.mpr (count.trans f.natDegree_derivative.symm),count,?_⟩
  intro x hx
  by_contra bad
  have outside : x ∉ f.roots := fun h => bad (params x h)
  have fne : f ≠ 0 := by intro h; simp [h] at hn
  have notroot : f.eval x ≠ 0 := fun h => outside ((Polynomial.mem_roots fne).2 h)
  have dh : f.derivative.eval x = 0 := Polynomial.isRoot_of_mem_roots hx
  have zero := hf.eval_derivative_div_eval_of_ne_zero notroot
  rw [dh,zero_div] at zero
  have many : 0 < f.roots.card := hf.natDegree_eq_card_roots ▸ hn
  rcases lt_or_ge x 0 with left | nonneg
  · have neg := allPositive f.roots (fun z => -(1/(x-z)))
      (fun z hz => by have := (params z hz).1; exact neg_pos.mpr (div_neg_of_pos_of_neg (by norm_num) (by linarith))) many
    have heq (s : Multiset ℝ) : (s.map (fun z => -(1/(x-z)))).sum =
        -(s.map (fun z => 1/(x-z))).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add_rev]
        exact add_comm _ _
    rw [heq,←zero,neg_zero] at neg
    exact (lt_irrefl _ neg)
  · have right : 1 < x := lt_of_not_ge (fun h => bad ⟨nonneg,h⟩)
    have pos := allPositive f.roots (fun z => 1/(x-z))
      (fun z hz => div_pos (by norm_num) (sub_pos.mpr ((params z hz).2.trans_lt right))) many
    rw [←zero] at pos
    exact lt_irrefl _ pos

/-- At each real argument, the unnormalised characteristic polynomial after
    deleting a uniformly selected index is exactly the derivative. Repeated
    parameters remain separate indices. -/
theorem deletedCharacteristic {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (x : ℝ) :
    ((∏ i, (X-C (p i))).derivative.eval x) =
      ∑ i, ∏ j ∈ univ.erase i, (x-p j) := by
  simp [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum,Polynomial.eval_prod]

/-- Deleting one uniform index gives the characteristic polynomial of s-1
    Bernoulli parameters in [0,1], even when the input parameters differ. -/
theorem compressedRow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ r : Multiset ℝ, r.card = Fintype.card ι-1 ∧ (∀ z ∈ r, 0 ≤ z ∧ z ≤ 1) ∧
      ∀ x : ℝ, (∑ i, ∏ j ∈ univ.erase i, (x-p j)) =
        (Fintype.card ι : ℝ) * (r.map (fun z => x-z)).prod := by
  classical
  let f : ℝ[X] := ∏ i, (X-C (p i))
  let list : Multiset ℝ := (univ : Finset ι).val.map p
  have defn : f = (list.map (fun z => X-C z)).prod := by
    change ((univ : Finset ι).val.map (fun i => X-C (p i))).prod =
      (((univ : Finset ι).val.map p).map (fun z => X-C z)).prod
    rw [Multiset.map_map]
    rfl
  have roots : f.roots = list := by rw [defn,Polynomial.roots_multiset_prod_X_sub_C]
  have degree : f.natDegree = Fintype.card ι := by
    rw [defn,Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    simp [list]
  have split : f.Splits := Polynomial.splits_iff_card_roots.mpr (by simp [roots,degree,list])
  have interval : ∀ z ∈ f.roots, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rw [roots] at hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact hp i
  obtain ⟨ds,dc,dr⟩ := derivativeParameters f split (degree ▸ Fintype.card_pos) interval
  refine ⟨f.derivative.roots,dc.trans (by rw [degree]),dr,fun x => ?_⟩
  rw [←deletedCharacteristic,←show f = ∏ i, (X-C (p i)) by rfl,ds.eval_eq_prod_roots,
      Polynomial.leadingCoeff_derivative,degree,Polynomial.Monic.leadingCoeff (Polynomial.monic_prod_X_sub_C p univ),one_mul]

/-- A separated lower bound for the directed pair loss h*p*r used in the
    column support certificate. -/
theorem separatedProduct (h p r u v : ℝ) {e : ℝ} (he : 0 < e) :
    h*p*u+v*(r-u)-(e*(h*p-v)^2+(r-u)^2/e)/2 ≤ h*p*r := by
  have sq := sq_nonneg (e*(h*p-v)+(r-u))
  field_simp
  apply (le_of_mul_le_mul_left ?_ he)
  field_simp
  nlinarith

/-- Under one incidence bound on every colour, the selected four-rows in a
    greedy matching cover the full family of four-rows. -/
theorem matchingArithmetic {rows degree t : ℕ}
    (covers : rows ≤ t*(1+4*(degree-1))) (needed : (1+4*(degree-1))*(3-1) < rows) :
    3 ≤ t := by
  by_contra h
  have bound : t ≤ 2 := by omega
  have := Nat.mul_le_mul_right (1+4*(degree-1)) bound
  omega

def markUnits : ℕ → ℤ
  | 0 => 0 | 1 => 1000000 | 2 => 133884 | 3 => 59219 | 4 => 31221
  | 5 => 16503 | 6 => 7420 | 7 => 2358 | _ => 0

def original (j : ℕ) : ℤ := if j=0 then 1866116 else markUnits j

def remainderUnits (j : ℕ) : ℤ :=
  if j=0 then 1870116 else if j ≤ 7 then markUnits j-2000*(j:ℤ)*(j-1)
    else -81642-29062*((j-7:ℕ):ℤ)

def count (n j : ℕ) : ℕ := n.factorial/(j.factorial*(n-j).factorial)

def bern (n : ℕ) (a : ℚ) (g : ℕ → ℤ) : ℚ :=
  ((List.range (n+1)).map (fun j => (g j : ℚ)*count n j*(a/n)^j*(1-a/n)^(n-j))).sum/1000000

def miss : ℚ := (3/4)^6*(4/5)^2
def balancedPair : ℚ := miss^2*(40*39-720*0.0742-320*0.0605)
def balancedPrice : ℚ :=
  let u : ℚ := 60*0.031221/4+16*0.016503/5
  let p : ℚ := 60*0.031221/4*(59/4+16/5)+16*0.016503/5*(60/4+15/5)
  let t : ℚ := 60*0.031221/4*(59*58/16+2*59*16/20+16*15/25)+
    16*0.016503/5*(60*59/16+2*60*15/20+15*14/25)
  0.0725+0.00481*u+0.001237*p+0.000004*t+(3/2)^60*(7/5)^16*(41/61)^76/2000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem shape :
    (∀ j : Fin 41, markUnits j ≤ remainderUnits j+2000*(j:ℤ)*(j-1)) ∧
    (∀ j : Fin 39, remainderUnits (j+1)-remainderUnits j ≤
      remainderUnits ((j:ℕ)+2)-remainderUnits ((j:ℕ)+1)) := by decide +kernel

theorem balancedLoss : ∀ i : Fin 7, ∀ j : Fin 3,
    0.0742*(i:ℚ)+0.0605*(j:ℚ) ≤ 1-(8/9:ℚ)^(i:ℕ)*(15/16:ℚ)^(j:ℕ) := by decide +kernel

theorem balancedBudget :
    bern 37 (40*miss) remainderUnits+balancedPair/500 < 0.087113 ∧
    0.08755 < balancedPrice ∧ balancedPrice < 0.08756 ∧
    0.08951 < bern 40 (40*miss) original := by decide +kernel

end TriangleFreeTransition.Cap77RowBalance
