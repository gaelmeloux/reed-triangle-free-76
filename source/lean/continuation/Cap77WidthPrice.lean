import Cap77WidthChart
import Cap77WidthPlanes

namespace TriangleFreeTransition.Cap77WidthPrice
open Finset Cap77WidthChart Cap77WidthPlanes PairStar TripleStar UpperCount

private theorem minInterval {a l x h : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    min (a*l) (a*h) ≤ a*x := by
  rcases le_total 0 a with pos | neg
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo pos)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi neg)

private theorem maxInterval {a l x h : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    a*x ≤ max (a*l) (a*h) := by
  rcases le_total 0 a with pos | neg
  · exact (mul_le_mul_of_nonneg_left hi pos).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left lo neg).trans (le_max_left _ _)

private theorem reachedLow {b z : Box} {t : Tree} {v : Witness}
    (path : Reaches b t z v) (ord : b.rl ≤ b.rh) : b.rl ≤ z.rl := by
  induction path with
  | here => exact le_rfl
  | @left b _ _ _ _ _ ih =>
    have h : b.rl ≤ (split b).1.rl ∧ (split b).1.rl ≤ (split b).1.rh := by
      unfold split
      split <;> dsimp <;> constructor <;> linarith
    exact h.1.trans (ih h.2)
  | @right b _ _ _ _ _ ih =>
    have h : b.rl ≤ (split b).2.rl ∧ (split b).2.rl ≤ (split b).2.rh := by
      unfold split
      split <;> dsimp <;> constructor <;> linarith
    exact h.1.trans (ih h.2)

private theorem tickWeight (s : ℕ) (hs : 2 ≤ s) :
    (markNat s : ℝ)/1000000 = w s := by
  by_cases h : s < 8
  · interval_cases s <;> norm_num [markNat,w]
  · rw [wTail s (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ s by omega)
    rw [Nat.add_comm]
    norm_num [markNat]

private noncomputable def realLower (b : Box) (v : Witness) (k : ℕ) : ℝ :=
  let s : ℕ := k+2
  let x : ℝ := 1/(s:ℝ)
  let y : ℝ := (markNat s:ℝ)*x/1000000
  let a : ℝ := (v.alpha:ℝ)/100000000
  let d : ℝ := (v.beta:ℝ)/100000000
  let t : ℝ := (v.theta:ℝ)/1000000
  let row := rowTicks[k]!
  let tan := t*(1-76*(normLogUpperTick:ℝ)/scale-(v.logThetaUpper:ℝ)/scale)/2000
  let fee := y*(0.00368919+0.001237*((b.rl:ℝ)-x)+0.000004*(((b.rl:ℝ)-x)^2-(b.rh:ℝ)/2+x^2))
  0.07575+tan+min (a*b.rl) (a*b.rh)+min (d*b.cl) (d*b.ch)+
    76*(fee+t*(row.logGainLo:ℝ)/scale/2000-a*x-
      max (d*(row.logCostLo:ℝ)/scale) (d*(row.logCostHi:ℝ)/scale))

private theorem castLower (b : Box) (v : Witness) (k : ℕ) :
    (lower b v k : ℝ) = realLower b v k := by
  unfold lower realLower
  push_cast
  rfl

/-- A point of the certified rectangle and rowwise log enclosures turn every
    checked per-width inequality at this leaf into the actual ordered price. -/
theorem leafPrice {I : Type*} [DecidableEq I] (U : Finset I) (s : I → ℕ)
    (card : U.card = 76) (width : ∀ i ∈ U, 2 ≤ s i ∧ s i ≤ 40)
    {tree : Tree} {b : Box} {v : Witness} (path : Reaches initial tree b v)
    (inside : Inside b (∑ i ∈ U, 1/(s i:ℝ))
      (∑ i ∈ U, (s i:ℝ)*Real.log ((s i:ℝ)/((s i:ℝ)-1))))
    (paid : ∀ k : ℕ, k < 39 → upper v ≤ lower b v k)
    (rows : ∀ k : ℕ, k < 39 →
      let z : ℝ := (k+2:ℕ)
      let e := rowTicks[k]!
      (e.logCostLo:ℝ)/scale ≤ z*Real.log (z/(z-1)) ∧
      z*Real.log (z/(z-1)) ≤ (e.logCostHi:ℝ)/scale ∧
      (e.logGainLo:ℝ)/scale ≤ Real.log (1+2/z))
    (logNorm : Real.log ((61:ℝ)/41) ≤ (normLogUpperTick:ℝ)/scale)
    (logTheta : Real.log ((v.theta:ℝ)/1000000) ≤ (v.logThetaUpper:ℝ)/scale) :
    (upper v:ℝ) ≤ 0.07575+0.00368919*(∑ i ∈ U, w (s i)/(s i:ℝ))+
      0.001237*pairs U w s+0.000004*triples U w s+
      0.0005*((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76) := by
  let x (i : I) : ℝ := 1/(s i:ℝ)
  let y (i : I) : ℝ := w (s i)/(s i:ℝ)
  let c (i : I) : ℝ := (s i:ℝ)*Real.log ((s i:ℝ)/((s i:ℝ)-1))
  let g (i : I) : ℝ := Real.log (1+2/(s i:ℝ))
  let a : ℝ := (v.alpha:ℝ)/100000000
  let d : ℝ := (v.beta:ℝ)/100000000
  let t : ℝ := (v.theta:ℝ)/1000000
  let tan : ℝ := t*(1-76*(normLogUpperTick:ℝ)/scale-(v.logThetaUpper:ℝ)/scale)/2000
  let ma := min (a*(b.rl:ℝ)) (a*(b.rh:ℝ))
  let md := min (d*(b.cl:ℝ)) (d*(b.ch:ℝ))
  let base : ℝ := ((upper v:ℝ)-0.07575-tan-ma-md)/76
  let fee (i : I) := y i*(0.00368919+0.001237*((b.rl:ℝ)-x i)+
    0.000004*(((b.rl:ℝ)-x i)^2-(b.rh:ℝ)/2+(x i)^2))
  have tnon : 0 ≤ t := by dsimp [t]; positivity
  have rowPlane (i : I) (hi : i ∈ U) : a*x i+d*c i+base ≤ fee i+t*g i/2000 := by
    let k := s i - 2
    obtain ⟨slo,shi⟩ := width i hi
    have eqk : k+2 = s i := by dsimp [k]; omega
    have small : k < 39 := by dsimp [k]; omega
    let e := rowTicks[k]!
    have h : (upper v:ℝ) ≤ realLower b v k :=
      (show (upper v:ℝ) ≤ (lower b v k:ℝ) by exact_mod_cast paid k small).trans_eq (castLower b v k)
    have logs := rows k small
    dsimp only at logs
    rw [eqk] at logs
    have co : d*c i ≤ max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale) := by
      simpa only [mul_div_assoc] using (maxInterval (a:=d) logs.1 logs.2.1)
    have gain : t*(e.logGainLo:ℝ)/scale ≤ t*g i := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left logs.2.2 tnon
    have wy : (markNat (s i):ℝ)*x i/1000000 = y i := by
      rw [show (markNat (s i):ℝ)*x i/1000000 = (markNat (s i):ℝ)/1000000*x i by ring,
        tickWeight (s i) (width i hi).1]
      dsimp [x,y]
      ring
    dsimp only [realLower] at h
    rw [eqk] at h
    change (upper v:ℝ) ≤ 0.07575+tan+ma+md+76*(
      (markNat (s i):ℝ)*x i/1000000*(0.00368919+0.001237*((b.rl:ℝ)-x i)+
        0.000004*(((b.rl:ℝ)-x i)^2-(b.rh:ℝ)/2+(x i)^2))+
      t*(e.logGainLo:ℝ)/scale/2000-a*x i-
      max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale)) at h
    rw [wy] at h
    change (upper v:ℝ) ≤ 0.07575+tan+ma+md+76*(fee i+t*(e.logGainLo:ℝ)/scale/2000-
      a*x i-max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale)) at h
    dsimp only [base]
    linarith only [h,co,gain]
  have combined := widthPlane U x c (fun i => fee i+t*g i/2000) a d base rowPlane
  rw [card] at combined
  simp only [sum_add_distrib,← sum_div,←mul_sum,Nat.cast_ofNat] at combined
  obtain ⟨rlo,rhi,clo,chi⟩ := inside
  have minimumA : ma ≤ a*(∑ i ∈ U, x i) := minInterval rlo rhi
  have minimumD : md ≤ d*(∑ i ∈ U, c i) := minInterval clo chi
  have slice : (upper v:ℝ) ≤ 0.07575+tan+(∑ i ∈ U, fee i)+t*(∑ i ∈ U, g i)/2000 := by
    dsimp only [base] at combined
    linarith only [combined,minimumA,minimumD]
  have leftQ := reachedLow path (by norm_num [initial] : initial.rl ≤ initial.rh)
  have left : (1:ℝ)/2 ≤ b.rl := by
    change (19/10:ℚ) ≤ b.rl at leftQ
    have h : ((19:ℚ)/10:ℝ) ≤ b.rl := by exact_mod_cast leftQ
    linarith
  have limits (i) (hi : i ∈ U) : 0 ≤ x i ∧ x i ≤ 1/2 ∧ x i ≤ (b.rl:ℝ) := by
    have s2 : (2:ℝ) ≤ s i := by exact_mod_cast (width i hi).1
    have bound : x i ≤ 1/2 := by dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) s2
    exact ⟨by dsimp [x]; positivity, bound,bound.trans left⟩
  have mark (i) (_ : i ∈ U) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have floor := localFloor U x y limits mark rlo rhi 0.00368919
  obtain ⟨pair,triple⟩ := orderedIdentities U s
  change pairs U w s = ∑ i ∈ U, y i*((∑ j ∈ U, x j)-x i) at pair
  change triples U w s = ∑ i ∈ U, y i*(((∑ j ∈ U, x j)-x i)^2-(∑ j ∈ U, (x j)^2)+(x i)^2) at triple
  rw [←pair,←triple] at floor
  change (∑ i ∈ U, fee i) ≤ 0.00368919*(∑ i ∈ U, y i)+0.001237*pairs U w s+
    0.000004*triples U w s at floor
  have vpos (i) (_ : i ∈ U) : 0 < 1+2/(s i:ℝ) := by positivity
  have productBound : tan+t*(∑ i ∈ U, g i)/2000 ≤
      0.0005*((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76) := by
    rcases eq_or_lt_of_le tnon with zero | positive
    · dsimp only [tan]
      rw [←zero]
      simpa using (show (0:ℝ) ≤ 0.0005*((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76) by
        have p := prod_nonneg (s:=U) (fun i hi => (vpos i hi).le)
        positivity)
    · have tang := productTangent U (fun i => 1+2/(s i:ℝ)) vpos
        (norm:=(61/41:ℝ)^76) (by positivity) positive
      rw [Real.log_pow] at tang
      change t*(1+(∑ i ∈ U, g i)-76*Real.log ((61:ℝ)/41)-Real.log t) ≤ _ at tang
      change Real.log t ≤ (v.logThetaUpper:ℝ)/scale at logTheta
      have bracket : 1+(∑ i ∈ U, g i)-76*(normLogUpperTick:ℝ)/scale-(v.logThetaUpper:ℝ)/scale ≤
          1+(∑ i ∈ U, g i)-76*Real.log ((61:ℝ)/41)-Real.log t := by
        rw [mul_div_assoc 76 (normLogUpperTick:ℝ) (scale:ℝ)]
        exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left logNorm (by norm_num : (0:ℝ) ≤ 76)) _) logTheta
      have priced := (mul_le_mul_of_nonneg_left bracket tnon).trans tang
      calc
        _ = t*(1+(∑ i ∈ U, g i)-76*(normLogUpperTick:ℝ)/scale-(v.logThetaUpper:ℝ)/scale)/2000 := by
          dsimp only [tan]
          ring
        _ ≤ ((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76)/2000 := div_le_div_of_nonneg_right priced (by norm_num)
        _ = _ := by ring
  change (upper v:ℝ) ≤ 0.07575+0.00368919*(∑ i ∈ U, y i)+0.001237*pairs U w s+
    0.000004*triples U w s+0.0005*((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76)
  linarith only [slice,floor,productBound]

end TriangleFreeTransition.Cap77WidthPrice
