import UpperEnvelopeShape
import UpperCount
import Cap85Peak

namespace TriangleFreeTransition.UpperEnvelope
open Finset Cap85Peak UpperCount

private theorem massFactor (p : ℝ) :
    mass p p = (1-p)^37 * headPoly.eval p := by
  norm_num [mass, headPoly, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow]
  ring

private theorem peakBox {a b : ℝ} (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (hb : Real.exp (31.06048*b) * mass b a ≤ 2.3252)
    (p : ℝ) (h : p ∈ Set.Icc a b) : objective p ≤ 2.3252 := by
  have p0 := a0.trans h.1
  have p1 := h.2.trans b1
  have pos : 0 ≤ mass p p := by
    unfold mass
    have hsub : 0 ≤ 1-p := sub_nonneg.mpr p1
    positivity
  have hE : Real.exp (31.06048*p) ≤ Real.exp (31.06048*b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (by norm_num))
  change Real.exp _ * _ * _ ≤ _
  rw [mul_assoc, ←massFactor]
  exact (mul_le_mul hE (mass_mono_box p0 p1 h.1 h.2) pos (Real.exp_pos _).le).trans hb

private theorem fullMass (p : ℝ) :
    (∑ j ∈ range 45, ((44 : ℕ).choose j : ℝ)*p^j*(1-p)^(44-j)*phi j) = mass p p := by
  rw [←sum_subset (s₁ := range 8) (s₂ := range 45) (by decide)]
  · norm_num [Finset.sum_range_succ, Nat.choose, phi, w, mass]
    ring
  · intro i _ hi
    rw [phiTail i (by simpa using hi), mul_zero]

/-- At every conditional coupon mean the binomial expectation of the convex
majorant obeys the exponential envelope for the cap-85 induction. -/
theorem binomialEnvelope (A : ℝ) (hA : 0 ≤ A) (hA' : A ≤ 44) :
    (∑ j ∈ range 45, ((44 : ℕ).choose j : ℝ) * (A/44)^j *
      (1-A/44)^(44-j) * phi j) ≤ prefactor * Real.exp (-gamma*A) := by
  have valid : A/44 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have bound := ofPeakBounds (peakBox (by norm_num) (by norm_num) peakOne)
    (peakBox (by norm_num) (by norm_num) (by
      simpa only [show (0.1319890 : ℝ) = 0.131989 by norm_num] using peakTwo))
    (peakBox (by norm_num) (by norm_num) peakThree) valid
  change Real.exp _ * _ * _ ≤ _ at bound
  rw [mul_assoc, ←massFactor, show 31.06048*(A/44) = gamma*A by unfold gamma; ring] at bound
  rw [fullMass, neg_mul, Real.exp_neg, ←div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact bound.trans_eq (by norm_num [prefactor])

end TriangleFreeTransition.UpperEnvelope
