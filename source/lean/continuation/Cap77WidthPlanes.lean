import Cap77ProductGraph

namespace TriangleFreeTransition.Cap77WidthPlanes
open Finset PairStar TripleStar UpperCount

private theorem pairOn {I : Type*} [DecidableEq I] (U : Finset I) (x : I → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, x i*x j) =
      (∑ i ∈ U, x i)^2 - ∑ i ∈ U, (x i)^2 := by
  simp_rw [←mul_sum]
  calc
    _ = ∑ i ∈ U, (x i*(∑ j ∈ U, x j) - (x i)^2) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_erase_add U x hi]
      ring
    _ = _ := by rw [sum_sub_distrib,←sum_mul]; ring

/-- Exact linearization of both ordered deletion prices at a fixed reciprocal total. -/
theorem orderedIdentities {I : Type*} [DecidableEq I] (U : Finset I) (s : I → ℕ) :
    let x := fun i => 1/(s i:ℝ)
    let y := fun i => w (s i)/(s i:ℝ)
    let r := ∑ i ∈ U, x i
    let r₂ := ∑ i ∈ U, (x i)^2
    pairs U w s = ∑ i ∈ U, y i*(r-x i) ∧
      triples U w s = ∑ i ∈ U, y i*((r-x i)^2-r₂+(x i)^2) := by
  dsimp only
  constructor
  · rw [pairs_eq_nested]
    apply sum_congr rfl
    intro i hi
    have h := sum_erase_add U (fun k => 1/(s k:ℝ)) hi
    rw [show (∑ k ∈ U, 1/(s k:ℝ))-1/(s i:ℝ) = ∑ k ∈ U.erase i, 1/(s k:ℝ) by linarith,
      mul_sum]
    apply sum_congr rfl
    intros
    ring
  · unfold triples
    apply sum_congr rfl
    intro i hi
    have x := sum_erase_add U (fun k => 1/(s k:ℝ)) hi
    have xx := sum_erase_add U (fun k => (1/(s k:ℝ))^2) hi
    have pc := pairOn (U.erase i) (fun k => 1/(s k:ℝ))
    rw [show ((∑ k ∈ U, 1/(s k:ℝ))-1/(s i:ℝ))^2-(∑ k ∈ U, (1/(s k:ℝ))^2)+(1/(s i:ℝ))^2 =
        ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, 1/(s j:ℝ)*(1/(s k:ℝ)) by
      rw [pc]; have z : (∑ k ∈ U, 1/(s k:ℝ))-1/(s i:ℝ) = ∑ k ∈ U.erase i, 1/(s k:ℝ) := by linarith
      rw [z]; linarith, mul_sum]
    apply sum_congr rfl
    intros j hj
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring

/-- A box in the two statistics gives per-width lower payments, including the signed
    square term. The mark weights can depend on all the widths. -/
theorem localFloor {I : Type*} (U : Finset I) (x y : I → ℝ) {lo hi : ℝ}
    (small : ∀ i ∈ U, 0 ≤ x i ∧ x i ≤ 1/2 ∧ x i ≤ lo)
    (mark : ∀ i ∈ U, 0 ≤ y i) (bot : lo ≤ ∑ i ∈ U, x i) (top : (∑ i ∈ U, x i) ≤ hi)
    (rate : ℝ) :
    (∑ i ∈ U, y i*(rate + 0.001237*(lo-x i) + 0.000004*((lo-x i)^2-hi/2+(x i)^2))) ≤
      rate*(∑ i ∈ U, y i)+0.001237*(∑ i ∈ U, y i*((∑ j ∈ U, x j)-x i))+
        0.000004*(∑ i ∈ U, y i*(((∑ j ∈ U, x j)-x i)^2-(∑ j ∈ U, (x j)^2)+(x i)^2)) := by
  have sq := sum_le_sum (s:=U) (fun i hi => show (x i)^2 ≤ x i/2 by
    nlinarith only [mul_nonneg (small i hi).1 (sub_nonneg.mpr (small i hi).2.1)])
  rw [←sum_div] at sq
  have r₂ : (∑ j ∈ U, (x j)^2) ≤ hi/2 := by linarith only [sq,top]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i iU
  have sqlo := pow_le_pow_left₀ (sub_nonneg.mpr (small i iU).2.2) (sub_le_sub_right bot (x i)) 2
  have term := mul_le_mul_of_nonneg_left
    (show rate+0.001237*(lo-x i)+0.000004*((lo-x i)^2-hi/2+(x i)^2) ≤
      rate+0.001237*((∑ j ∈ U, x j)-x i)+0.000004*(((∑ j ∈ U, x j)-x i)^2-
      (∑ j ∈ U, (x j)^2)+(x i)^2) by linarith only [bot,r₂,sqlo]) (mark i iU)
  linarith only [term]

/-- Exponential tangents are simultaneous lower bounds for an unrestricted product. -/
theorem productTangent {I : Type*} (U : Finset I) (v : I → ℝ)
    (pos : ∀ i ∈ U, 0 < v i) {norm theta : ℝ} (hn : 0 < norm) (ht : 0 < theta) :
    theta*(1+(∑ i ∈ U, Real.log (v i))-Real.log norm-Real.log theta) ≤
      (∏ i ∈ U, v i)/norm := by
  let z := (∑ i ∈ U, Real.log (v i))-Real.log norm-Real.log theta
  have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) ht.le
  have value : Real.exp z = ((∏ i ∈ U, v i)/norm)/theta := by
    dsimp [z]
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log hn,Real.exp_log ht,Real.exp_sum]
    rw [prod_congr rfl (fun i hi => Real.exp_log (pos i hi))]
  rw [value] at t
  have scalar : theta*(((∏ i ∈ U, v i)/norm)/theta) = (∏ i ∈ U, v i)/norm := by
    field_simp [ne_of_gt ht]
  rw [scalar] at t
  dsimp [z] at t
  linarith only [t]

/-- Affine planes are evaluated at every row. This leaves both continuous
    statistics free anywhere in their certified interval. -/
theorem widthPlane {I : Type*} (U : Finset I) (x c g : I → ℝ)
    (a b k : ℝ) (planes : ∀ i ∈ U, a*x i+b*c i+k ≤ g i) :
    a*(∑ i ∈ U, x i)+b*(∑ i ∈ U, c i)+U.card*k ≤ ∑ i ∈ U, g i := by
  have h := sum_le_sum planes
  simpa only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] using h

/-- The log brackets used for reciprocal row charges, the norm and product tangents. -/
theorem logSeriesBounds (z : ℝ) (hz : 1 ≤ z) :
    let t := (z-1)/(z+1)
    let poly := 2*(∑ i ∈ range 15, t^(2*i+1)/(2*(i:ℝ)+1))
    poly ≤ Real.log z ∧ Real.log z ≤ poly + 2*t^31/(1-t*t) := by
  dsimp only
  let t := (z-1)/(z+1)
  have h : 0 < z+1 := by linarith
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz) h.le
  have h1 : t < 1 := (div_lt_one h).mpr (by linarith)
  have id : (1+t)/(1-t) = z := by dsimp only [t]; field_simp; ring
  have l := Real.sum_range_le_log_div h0 h1 15
  have u := Real.log_div_le_sum_range_add h0 h1 15
  rw [id] at l u
  change 2*(∑ i ∈ range 15, t^(2*i+1)/(2*(i:ℝ)+1)) ≤ Real.log z ∧
    Real.log z ≤ 2*(∑ i ∈ range 15, t^(2*i+1)/(2*(i:ℝ)+1)) + 2*t^31/(1-t*t)
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_two] at u
  rw [show 2*t^31/(1-t*t) = 2*(t^31/(1-t*t)) by ring]
  constructor <;> linarith only [l,u]

/-- A positive 256th power eliminates exponentials from the scalar tests. -/
theorem geometricLower (c : ℝ) (hc : 0 ≤ c) :
    let x := c/10240
    (max 0 (1-x+x^2/2-x^3/6+x^4/24-x^5/120))^256 ≤ Real.exp (-c/40) := by
  dsimp only
  let x := c/10240
  have before := Cap79Probability.polynomialLower x (show 0 ≤ x by dsimp [x]; positivity)
  have bound := pow_le_pow_left₀ (le_max_left (0:ℝ) _)
    (max_le (Real.exp_pos _).le before) 256
  rw [←Real.exp_natCast_mul] at bound
  norm_num only [Nat.cast_ofNat] at bound
  rw [show (256:ℝ)*(-x) = -c/40 by dsimp [x]; ring] at bound
  exact bound

end TriangleFreeTransition.Cap77WidthPlanes
