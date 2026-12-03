import Cap79Tracked
import Cap79Scalar

namespace TriangleFreeTransition.Cap79Reward
open Cap79Tracked Cap79Scalar Cap79Suffix UpperCount

theorem wq_eq_wMono (k : ℕ) : (wq k : ℝ) = wMono k := by
  by_cases small : k < 8
  · interval_cases k <;> norm_num [wq,wi,wMono,w]
  · have z : wi k = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
      rw [Nat.add_comm]
      rfl
    simp [wq,z,wMono,wTail k (by omega),show k ≠ 0 by omega]

/-- Integer recurrence and the probabilistic deferred-row operator coincide. -/
theorem iter_eq_raw (h v : ℕ) (hv : 0 < v) (k : ℕ) :
    ((step v)^[h] wMono) k = (raw h v k:ℝ)/(1000000*(v:ℝ)^h) := by
  induction h generalizing k with
  | zero => simpa [raw,wq] using (wq_eq_wMono k).symm
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    change (1-((min v k:ℕ):ℝ)/v)*((step v)^[h] wMono) k +
      (((min v k:ℕ):ℝ)/v)*((step v)^[h] wMono) (k-1) = _
    rw [ih,ih]
    simp only [raw,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (min_le_left v k),pow_succ]
    have vp : (v:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
    field_simp

theorem major (n h v : ℕ) (hn : n ≤ 41) (hh : h=0 ∨ h=4) (hv : 2≤v) (hv' : v≤41) :
    ∀ k, ((step v)^[h] wMono) k ≤ (reward n h v k:ℝ) := by
  apply flatMajor n h v
  · intro k hk
    simp only [reward,Nat.sub_eq_zero_of_le hk,Nat.sub_self]
  · intro k hk
    rw [iter_eq_raw _ _ (by omega)]
    exact (shape n h v hn hh hv hv').2.2 k hk

end TriangleFreeTransition.Cap79Reward
