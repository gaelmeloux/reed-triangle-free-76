import Mathlib

namespace TriangleFreeTransition.Upper83Scalar

private def lowExp (x : ℚ) : ℚ :=
  let z := x/16
  (1 + z + z^2/2 + z^3/6)^16

private theorem lowExp_le (x : ℚ) (hx : 0 ≤ x) : (lowExp x : ℝ) ≤ Real.exp (x : ℝ) := by
  let z : ℝ := (x:ℝ)/16
  have hz : 0 ≤ z := by dsimp [z]; exact div_nonneg (by exact_mod_cast hx) (by norm_num)
  have h := Real.sum_le_exp_of_nonneg hz 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z + z^2/2 + z^3/6) h 16
  rw [←Real.exp_natCast_mul] at p
  unfold lowExp
  push_cast
  convert p using 1
  dsimp [z]
  norm_num
  ring

private structure Box where
  ul : ℚ
  uh : ℚ
  rl : ℚ
  rh : ℚ

private def meanFloor (b : Box) : ℚ :=
  let d := min 82 (43*b.rh-42*b.ul)
  max 0 (max (((1+2.20405)*43-d-0.551314*b.rh-(2.20405-0.551314)*b.uh)/9.06165)
             ((4*43-d-0.551314*b.rh-(3-0.551314)*b.uh)/20.086))

private def payment (b : Box) : ℚ := 0.056 + max 0 (b.rl-1)*b.ul/500

private def accepted (b : Box) : Bool := decide (
  b.uh < 0 ∨ b.rh < b.ul ∨ 16.1+7*b.uh < b.rl ∨ 13.4+11.1*b.uh < b.rl ∨
  1 ≤ payment b ∨ 2.3252 ≤ payment b * lowExp (0.70592 * meanFloor b))

private structure Profile (d r u a p : ℝ) : Prop where
  up : 0 ≤ u
  pp : 0 ≤ p
  ap : 0 ≤ a
  ur : u ≤ r
  maxd : d ≤ 82
  cutd : d ≤ 43*r-42*u
  line1 : r ≤ 16.1+7*u
  line2 : r ≤ 13.4+11.1*u
  pair : (r-1)*u ≤ p
  time1 : (1+2.20405)*43-d-0.551314*r-(2.20405-0.551314)*u ≤ 9.06165*a
  time2 : 4*43-d-0.551314*r-(3-0.551314)*u ≤ 20.086*a

private def Inside (b : Box) (r u : ℝ) : Prop :=
  (b.ul:ℝ) ≤ u ∧ u ≤ b.uh ∧ (b.rl:ℝ) ≤ r ∧ r ≤ b.rh

private theorem leaf {b : Box} {d r u a p : ℝ} (h : Profile d r u a p)
    (hBox : Inside b r u) (hlo : 0 ≤ b.ul) (ok : accepted b = true) :
    min 1 (2.3252*Real.exp (-0.70592*a)) ≤ 0.056+p/500 := by
  rcases hBox with ⟨hu,hu',hr,hr'⟩
  have hu0 : (0:ℝ) ≤ b.ul := by exact_mod_cast hlo
  have hp : (payment b : ℝ) ≤ 0.056 + p/500 := by
    unfold payment
    push_cast
    have cost : max 0 ((b.rl:ℝ)-1)*(b.ul:ℝ) ≤ p := by
      rcases max_cases (0:ℝ) ((b.rl:ℝ)-1) with ⟨e,_⟩ | ⟨e,hh⟩
      · rw [e, zero_mul]; exact h.pp
      · rw [e]
        exact (mul_le_mul (by linarith only [hr] : (b.rl:ℝ)-1 ≤ r-1) hu hu0
          (by linarith only [hh,hr])).trans h.pair
    linarith only [cost]
  have hp0 : (0:ℝ) ≤ (payment b : ℝ) := by
    exact_mod_cast (show 0 ≤ payment b by unfold payment; positivity [le_max_left (0:ℚ) (b.rl-1)])
  have hA : (meanFloor b : ℝ) ≤ a := by
    have dd : d ≤ min 82 (43*(b.rh:ℝ)-42*(b.ul:ℝ)) :=
      le_min h.maxd (by linarith only [h.cutd,hu,hr'])
    unfold meanFloor
    push_cast
    apply max_le h.ap
    apply max_le <;> apply (div_le_iff₀ (by norm_num)).mpr
    · linarith only [h.time1,dd,hu',hr']
    · linarith only [h.time2,dd,hu',hr']
  change decide _ = true at ok
  rcases of_decide_eq_true ok with e | e | e | e | e | e
  · have v : (b.uh:ℝ) < 0 := by exact_mod_cast e
    linarith only [v,hu',h.up]
  · have v : (b.rh:ℝ) < b.ul := by exact_mod_cast e
    linarith only [v,hu,hr',h.ur]
  · have v : 16.1+7*(b.uh:ℝ) < b.rl := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr e
      push_cast at hh
      exact hh
    linarith only [v,hu',hr,h.line1]
  · have v : 13.4+11.1*(b.uh:ℝ) < b.rl := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr e
      push_cast at hh
      exact hh
    linarith only [v,hu',hr,h.line2]
  · exact (min_le_left _ _).trans ((show (1:ℝ) ≤ payment b by exact_mod_cast e).trans hp)
  · have hfloor : 0 ≤ meanFloor b := le_max_left _ _
    have lx := lowExp_le (0.70592*meanFloor b) (mul_nonneg (by norm_num) hfloor)
    push_cast at lx
    have em : Real.exp (0.70592*(meanFloor b:ℝ)) ≤ Real.exp (0.70592*a) :=
      Real.exp_le_exp.mpr (by linarith only [hA])
    have ee : (2.3252:ℝ) ≤ (payment b : ℝ) * (lowExp (0.70592*meanFloor b) : ℝ) := by
      have hh := (Rat.cast_le (K := ℝ)).mpr e
      push_cast at hh
      exact hh
    have cert := ee.trans (mul_le_mul_of_nonneg_left (lx.trans em) hp0)
    apply (min_le_right _ _).trans
    apply le_trans _ hp
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact cert

private def part (b : Box) (flip : Bool) : Box :=
  if b.rh-b.rl ≤ (b.uh-b.ul)*1.25 then
    if flip then { b with ul := (b.ul+b.uh)/2 } else { b with uh := (b.ul+b.uh)/2 }
  else if flip then { b with rl := (b.rl+b.rh)/2 } else { b with rh := (b.rl+b.rh)/2 }

private def verify : ℕ → Box → Bool
  | 0, b => accepted b
  | k+1, b => if accepted b then true else verify k (part b false) && verify k (part b true)

private theorem verify_sound {d r u a p : ℝ} (h : Profile d r u a p)
    (k : ℕ) (b : Box) (hlo : 0 ≤ b.ul) (hBox : Inside b r u) (ok : verify k b = true) :
    min 1 (2.3252*Real.exp (-0.70592*a)) ≤ 0.056+p/500 := by
  induction k generalizing b with
  | zero => exact leaf h hBox hlo ok
  | succ k ih =>
    by_cases doneB : accepted b = true
    · exact leaf h hBox hlo doneB
    · simp [verify, doneB] at ok
      rcases hBox with ⟨hu,hu',hr,hr'⟩
      have hull : b.ul ≤ b.uh := by exact_mod_cast hu.trans hu'
      by_cases axis : b.rh-b.rl ≤ (b.uh-b.ul)*1.25
      · by_cases side : u ≤ ((b.ul:ℝ)+b.uh)/2
        · apply ih (part b false) (by simpa [part,axis] using hlo) _ ok.1
          simpa [Inside,part,axis] using And.intro hu (And.intro side (And.intro hr hr'))
        · apply ih (part b true) (by simp [part,axis]; linarith) _ ok.2
          simpa [Inside,part,axis] using And.intro (le_of_not_ge side) (And.intro hu' (And.intro hr hr'))
      · by_cases side : r ≤ ((b.rl:ℝ)+b.rh)/2
        · apply ih (part b false) (by simpa [part,axis] using hlo) _ ok.1
          simpa [Inside,part,axis] using And.intro hu (And.intro hu' (And.intro hr side))
        · apply ih (part b true) (by simpa [part,axis] using hlo) _ ok.2
          simpa [Inside,part,axis] using And.intro hu (And.intro hu' (And.intro (le_of_not_ge side) hr'))

private def initial : Box := ⟨0,82,0,82⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate : verify 25 initial = true := by decide +kernel

theorem cap83Scalar (d r u a p : ℝ)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (ha : 0 ≤ a) (hur : u ≤ r) (hr : r ≤ 82)
    (hd : d ≤ 82) (hd' : d ≤ 43*r-42*u)
    (h1 : r ≤ 16.1+7*u) (h2 : r ≤ 13.4+11.1*u) (hp' : (r-1)*u ≤ p)
    (ht : (1+2.20405)*43-d-0.551314*r-(2.20405-0.551314)*u ≤ 9.06165*a)
    (ht' : 4*43-d-0.551314*r-(3-0.551314)*u ≤ 20.086*a) :
    min 1 (2.3252*Real.exp (-0.70592*a)) ≤ 0.056+p/500 := by
  apply verify_sound (d:=d) (r:=r) (u:=u) (a:=a) (p:=p)
    ⟨hu,hp,ha,hur,hd,hd',h1,h2,hp',ht,ht'⟩ 25 initial (by decide) _ certificate
  simpa [Inside,initial] using And.intro hu (And.intro (hur.trans hr) (And.intro (hu.trans hur) hr))

end TriangleFreeTransition.Upper83Scalar
