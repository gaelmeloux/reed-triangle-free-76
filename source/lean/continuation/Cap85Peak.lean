import Mathlib

namespace TriangleFreeTransition.Cap85Peak

/-- The binomial expectation with its increasing and decreasing factors
evaluated at separate endpoints. All coefficients include the binomial factor. -/
noncomputable def mass (p r : ℝ) : ℝ :=
  (466529/250000)*(1-r)^44 +
  44*p*(1-r)^43 +
  (15831783/125000)*p^2*(1-r)^42 +
  (196074109/250000)*p^3*(1-r)^41 +
  (4238281971/1000000)*p^4*(1-r)^40 +
  (2240298753/125000)*p^5*(1-r)^39 +
  (654727073/12500)*p^6*(1-r)^38 +
  (5647493709/62500)*p^7*(1-r)^37

theorem mass_mono_box {a p b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (lo : a ≤ p) (hi : p ≤ b) : mass p p ≤ mass b a := by
  have h : 0 ≤ 1-p := by linarith
  have ha : 0 ≤ 1-a := by linarith
  have hb : 0 ≤ b := by linarith
  unfold mass
  gcongr

private theorem peakOf (a b u : ℝ)
    (hx : 0 ≤ 31.06048*b/8) (hx1 : 31.06048*b/8 ≤ 1)
    (tay : (∑ m ∈ Finset.range 12, (31.06048*b/8)^m/m.factorial) +
      (31.06048*b/8)^12*(12+1)/(Nat.factorial 12*12) ≤ u)
    (m0 : 0 ≤ mass b a) (budget : u^8*mass b a ≤ 2.3252) :
    Real.exp (31.06048*b) * mass b a ≤ 2.3252 := by
  have single := (Real.exp_bound' hx hx1 (n := 12) (by decide)).trans tay
  have power := pow_le_pow_left₀ (Real.exp_pos _).le single 8
  rw [← Real.exp_natCast_mul] at power
  have same : ((8 : ℕ) : ℝ) * (31.06048*b/8) = 31.06048*b := by ring
  rw [same] at power
  exact (mul_le_mul_of_nonneg_right power m0).trans budget

theorem peakOne : Real.exp (31.06048*0.0587889) * mass 0.0587889 0.0587888 ≤ 2.3252 := by
  apply peakOf _ _ 1.25640120 <;> norm_num [mass, Finset.sum_range_succ, Nat.factorial]

theorem peakTwo : Real.exp (31.06048*0.1319890) * mass 0.1319890 0.1319889 ≤ 2.3252 := by
  apply peakOf _ _ 1.66938488 <;> norm_num [mass, Finset.sum_range_succ, Nat.factorial]

theorem peakThree : Real.exp (31.06048*0.2121235) * mass 0.2121235 0.2121234 ≤ 2.3252 := by
  apply peakOf _ _ 2.27864786 <;> norm_num [mass, Finset.sum_range_succ, Nat.factorial]

end TriangleFreeTransition.Cap85Peak
