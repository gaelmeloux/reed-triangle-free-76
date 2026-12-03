import Cap79Scalar
import Cap79Probability

namespace TriangleFreeTransition.Cap79FastMass
open Finset Cap79Scalar Cap79Probability

private def term (n a k weight : ℕ) : ℕ :=
  if weight = 0 then 0 else chooseFast n k * a^k * (denom-a)^(n-k) * weight

private theorem term_eq (n a k w : ℕ) :
    term n a k w = chooseFast n k * a^k * (denom-a)^(n-k) * w := by
  by_cases h : w = 0 <;> simp [term,h]

/-- Successive backwards majorant coefficients and the integer Bernstein sum so far. -/
private structure Acc where
  current : ℕ
  next : ℕ
  total : ℕ

private def run (n h v a : ℕ) : ℕ → Acc
  | 0 =>
    let start := raw h v n
    ⟨start, max (raw h v (n-1)) start, 0⟩
  | i+1 =>
    let prev := run n h v a i
    ⟨prev.next, max (raw h v (n-(i+2))) (2*prev.next - prev.current),
      prev.total + term n a (n-i) prev.current⟩

private theorem run_eq (n h v a i : ℕ) :
    (run n h v a i).current = back n h v i ∧
    (run n h v a i).next = back n h v (i+1) ∧
    (run n h v a i).total = ∑ k ∈ range i, term n a (n-k) (back n h v k) := by
  induction i with
  | zero => simp [run,back]
  | succ i ih =>
    simp only [run, ih.1, ih.2.1, ih.2.2, sum_range_succ]
    exact ⟨trivial, rfl, trivial⟩

/-- All coefficient arithmetic is integral. Zero coefficients skip both large powers. -/
def fast (n h v : ℕ) (loss : ℚ) : ℚ :=
  let a := numerator loss n
  ((run n h v a (n+1)).total : ℚ) / ((denom:ℚ)^n * (1000000*(v:ℚ)^h))

theorem fast_eq (n h v : ℕ) (loss : ℚ) :
    fast n h v loss = mass n h v (prob loss n) := by
  let a := numerator loss n
  let coeff := fun k => term n a k (back n h v (n-k))
  have total : (run n h v a (n+1)).total = ∑ k ∈ range (n+1), coeff k := by
    rw [(run_eq n h v a (n+1)).2.2, ← sum_range_reflect coeff (n+1)]
    apply sum_congr rfl
    intro k hk
    have le : k ≤ n := mem_range_succ_iff.mp hk
    simp [coeff,Nat.sub_sub_self le]
  have ha : a ≤ denom := min_le_left ..
  have comp : 1 - prob loss n = ((denom-a : ℕ):ℚ)/denom := by
    change 1-(a:ℚ)/(denom:ℚ) = _
    rw [Nat.cast_sub ha]
    field_simp [denom]
  unfold fast
  change ((run n h v a (n+1)).total : ℚ) / _ = _
  rw [total, Nat.cast_sum, Finset.sum_div]
  unfold mass
  apply sum_congr rfl
  intro k hk
  have le : k ≤ n := mem_range_succ_iff.mp hk
  have split : (denom:ℚ)^n = (denom:ℚ)^k * (denom:ℚ)^(n-k) := by
    rw [← pow_add, Nat.add_sub_of_le le]
  rw [comp]
  simp only [coeff,term_eq,Nat.cast_mul,Nat.cast_pow,split,reward,prob,div_pow]
  dsimp [a]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end TriangleFreeTransition.Cap79FastMass
