import Cap79Prefix
import Cap81Binomial

namespace TriangleFreeTransition.Cap76Cover
open Finset UpperCount Cap79Prefix

def chart : List (ℚ × ℚ) :=
  [(2.20405,9.0617),(2.4,11.0232),(2.6,13.4638),(2.8,16.4447),(3,20.0856),(3.2,24.5326)]

private def coef : ℕ → ℕ
  | 0 => 1866116
  | 1 => 40000000
  | 2 => 104429520
  | 3 => 585083720
  | 4 => 2853287190
  | 5 => 10859106024
  | 6 => 28480779600
  | 7 => 43961514480
  | _ => 0

private def denominator : ℕ := 40960

/-- Integer Bernstein numerator over its fixed denominator at mean tick / 1024. -/
def mass (tick : ℕ) : ℚ :=
  ((∑ j ∈ range 8, coef j * tick^j * (denominator-tick)^(40-j) : ℕ) : ℚ) /
    (1000000 * (denominator : ℚ)^40)

private theorem binomial_eq {tick : ℕ} (ht : tick ≤ 10240) :
    binomial 40 ((tick:ℝ)/denominator) phi = (mass tick:ℝ) := by
  have hn : tick ≤ denominator := by dsimp [denominator]; omega
  have compl : 1-(tick:ℝ)/denominator = ((denominator-tick : ℕ):ℝ) / denominator := by
    rw [Nat.cast_sub hn]
    dsimp [denominator]
    ring
  unfold binomial
  rw [←sum_subset (s₁ := range 8) (s₂ := range (40+1)) (by decide)]
  · unfold mass
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    have small : j < 8 := mem_range.mp hj
    have coeff : (coef j : ℝ) = ((40 : ℕ).choose j:ℝ)*phi j*1000000 := by
      rw [Nat.choose_eq_factorial_div_factorial (show j ≤ 40 by omega)]
      interval_cases j <;> norm_num [coef,phi,w,Nat.factorial]
    rw [coeff,compl]
    have split : (denominator:ℝ)^40 = (denominator:ℝ)^j * (denominator:ℝ)^(40-j) := by
      rw [←pow_add, Nat.add_sub_of_le (by omega)]
    rw [split]
    simp only [div_pow]
    field_simp [show (denominator:ℝ) ≠ 0 by norm_num [denominator]]
  · intro j _ hj
    rw [phiTail j (by simpa using hj),mul_zero]

theorem coupon {I : Type*} [DecidableEq I] (W : Finset I) (L : I → Finset (Fin 40))
    (tick : ℕ) (ht : tick ≤ 10240)
    (ha : (tick:ℝ)/1024 ≤ ∑ c, ∏ i ∈ W, avoidCoupon (L i) c) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*(mass tick:ℝ) := by
  classical
  have anti : Antitone phi := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases small : n < 8
    · interval_cases n <;> norm_num [phi,w]
    · simp [phiTail _ (show 8 ≤ n by omega),phiTail _ (show 8 ≤ n+1 by omega)]
  have ta : (tick:ℝ) ≤ 10240 := by exact_mod_cast ht
  have h := prefixBound W L univ ((tick:ℝ)/denominator)
    ⟨by positivity, by dsimp [denominator]; linarith⟩ phi anti phiConvex (by
      rw [card_univ,Fintype.card_fin]
      dsimp only [denominator]
      linarith only [ha])
  rw [card_univ,Fintype.card_fin,binomial_eq ht] at h
  exact (sum_le_sum (s := starChoices W L) (fun g _ => wLePhi (missCount g))).trans h

private structure Box where
  ul : ℚ
  uh : ℚ
  rl : ℚ
  rh : ℚ

private def singletonFloor (b : Box) : ℚ := max 0 ((b.ul-0.134*b.rh)/0.866)

private def effective (b : Box) : ℚ :=
  let m := singletonFloor b
  min (min 75 (40*b.rh-39*b.ul)) (b.uh+max 0 (40-m)*max 0 (b.rh-m))

private def meanFloor (b : Box) : ℚ :=
  let d := effective b
  (chart.map (fun (t,e) => ((1+t)*40 - d - 0.551314*b.rh - (t-0.551314)*b.uh)/e)).foldr max 0

private def tick (b : Box) : ℕ := min 10240 ⌊1024*meanFloor b⌋₊

private def pairFloor (b : Box) := max 0 (b.rl-1)*b.ul
private def payment (b : Box) :=
  0.067+0.001025*pairFloor b+0.0000545*(max 0 (b.rl-2)*pairFloor b)

private def accepted (b : Box) : Bool := decide (
  b.rh < b.ul ∨ 14.66+7*b.uh < b.rl ∨ 12.26+11.1*b.uh < b.rl ∨
  1 ≤ payment b ∨ mass (tick b) ≤ payment b)

private structure Profile (d r u a p t z : ℝ) : Prop where
  up : 0 ≤ u
  ap : 0 ≤ a
  ur : u ≤ r
  md : d ≤ 75
  dr : d ≤ 40*r-39*u
  single : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 40 ∧ m ≤ u ∧ m ≤ r ∧ u ≤ 0.134*r+0.866*m ∧ d ≤ m+(40-m)*(r-m)
  line1 : r ≤ 14.66+7*u
  line2 : r ≤ 12.26+11.1*u
  pair : max 0 (r-1)*u ≤ p
  triple : max 0 (r-2)*p ≤ t
  tangent : ∀ v ∈ chart, (1+(v.1:ℝ))*40-d-0.551314*r-((v.1:ℝ)-0.551314)*u ≤ (v.2:ℝ)*a
  one : z ≤ 1
  bin : ∀ y : ℕ, y ≤ 10240 → (y:ℝ)/1024 ≤ a → z ≤ (mass y:ℝ)

private def Inside (b : Box) (r u : ℝ) : Prop :=
  (b.ul:ℝ) ≤ u ∧ u ≤ b.uh ∧ (b.rl:ℝ) ≤ r ∧ r ≤ b.rh

private theorem foldBound (l : List ℚ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ v ∈ l, (v:ℝ) ≤ a) :
    ((l.foldr max 0 : ℚ) : ℝ) ≤ a := by
  induction l with
  | nil => simpa using ha
  | cons x xs ih =>
    simp only [List.foldr_cons,Rat.cast_max]
    exact max_le (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))

private theorem foldPos (l : List ℚ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

private theorem chartPos (v : ℚ × ℚ) (hv : v ∈ chart) : 0.551314 ≤ v.1 ∧ 0 < v.2 := by
  simp [chart] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem leaf {b : Box} {d r u a p t z : ℝ} (h : Profile d r u a p t z)
    (hBox : Inside b r u) (hlo : 0 ≤ b.ul) (ok : accepted b = true) :
    z ≤ 0.067+0.001025*p+0.0000545*t := by
  rcases hBox with ⟨hu,hu',hr,hr'⟩
  have u0 : (0:ℝ) ≤ b.ul := by exact_mod_cast hlo
  have pp : 0 ≤ pairFloor b := mul_nonneg (le_max_left _ _) hlo
  have plo : (pairFloor b : ℝ) ≤ p := by
    unfold pairFloor
    push_cast
    exact (mul_le_mul (max_le_max_left 0 (by linarith only [hr])) hu u0 (le_max_left _ _)).trans h.pair
  have upper : (payment b : ℝ) ≤ 0.067+0.001025*p+0.0000545*t := by
    have ob := (mul_le_mul (max_le_max_left 0 (by linarith only [hr] : (b.rl:ℝ)-2 ≤ r-2))
      plo (by exact_mod_cast pp) (le_max_left _ _)).trans h.triple
    unfold payment
    push_cast
    linarith only [ob,plo]
  change decide _ = true at ok
  rcases of_decide_eq_true ok with e | e | e | e | e
  · have x : (b.rh:ℝ) < b.ul := by exact_mod_cast e
    linarith only [x,h.ur,hu,hr']
  · have x := (Rat.cast_lt (K := ℝ)).mpr e
    push_cast at x
    linarith only [x,h.line1,hr,hu']
  · have x := (Rat.cast_lt (K := ℝ)).mpr e
    push_cast at x
    linarith only [x,h.line2,hr,hu']
  · exact h.one.trans ((show (1:ℝ) ≤ payment b by exact_mod_cast e).trans upper)
  · obtain ⟨m,hm,h40,hmu,hmr,hmlo,hmd⟩ := h.single
    have mlow : (singletonFloor b : ℝ) ≤ m := by
      unfold singletonFloor
      push_cast
      apply max_le hm
      norm_num
      linarith only [hmlo,hu,hr']
    have d1 : d ≤ min 75 (40*(b.rh:ℝ)-39*(b.ul:ℝ)) :=
      le_min h.md (by linarith only [h.dr,hr',hu])
    have d2 : d ≤ (b.uh:ℝ)+max 0 (40-(singletonFloor b:ℝ))*max 0 ((b.rh:ℝ)-(singletonFloor b:ℝ)) := by
      apply hmd.trans
      exact add_le_add (hmu.trans hu') (mul_le_mul
        ((sub_le_sub_left mlow 40).trans (le_max_right _ _))
        ((sub_le_sub hr' mlow).trans (le_max_right _ _))
        (sub_nonneg.mpr hmr) (le_max_left _ _))
    have dd : d ≤ (effective b : ℝ) := by
      unfold effective
      push_cast
      exact le_min d1 d2
    have aBound : (meanFloor b : ℝ) ≤ a := by
      apply foldBound _ _ h.ap
      intro n hn
      obtain ⟨⟨v,E⟩,hv,rfl⟩ := List.mem_map.mp hn
      have gp : (0.551314:ℝ) ≤ (v:ℝ) := by
        have hh := (Rat.cast_le (K:=ℝ)).mpr (chartPos _ hv).1
        norm_num at hh ⊢
        exact hh
      have ep : (0:ℝ) < (E:ℝ) := by exact_mod_cast (chartPos _ hv).2
      push_cast
      apply (div_le_iff₀ ep).mpr
      have tan := h.tangent _ hv
      dsimp only at tan
      linarith only [tan,dd,hr',mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr gp)]
    have mf : 0 ≤ meanFloor b := foldPos _
    have tk : tick b ≤ 10240 := min_le_left .. 
    have low : (tick b:ℝ)/1024 ≤ (meanFloor b:ℝ) := by
      have orig := Nat.floor_le (show 0 ≤ 1024*meanFloor b by positivity)
      have rat : (tick b:ℚ) ≤ 1024*meanFloor b :=
        (show (tick b:ℚ) ≤ (⌊1024*meanFloor b⌋₊:ℚ) by exact_mod_cast min_le_right 10240 _).trans orig
      have rr := (Rat.cast_le (K:=ℝ)).mpr rat
      push_cast at rr
      linarith only [rr]
    have bound := h.bin (tick b) tk (low.trans aBound)
    exact bound.trans ((show (mass (tick b) : ℝ) ≤ (payment b:ℝ) by exact_mod_cast e).trans upper)

private def part (b : Box) (flip : Bool) : Box :=
  if b.rh-b.rl ≤ (b.uh-b.ul)*1.25 then
    if flip then { b with ul := (b.ul+b.uh)/2 } else { b with uh := (b.ul+b.uh)/2 }
  else if flip then { b with rl := (b.rl+b.rh)/2 } else { b with rh := (b.rl+b.rh)/2 }

private def verify : ℕ → Box → Bool
  | 0, b => accepted b
  | k+1, b => if accepted b then true else verify k (part b false) && verify k (part b true)

private theorem verify_sound {d r u a p t z : ℝ} (h : Profile d r u a p t z)
    (k : ℕ) (b : Box) (hlo : 0 ≤ b.ul) (hBox : Inside b r u) (ok : verify k b = true) :
    z ≤ 0.067+0.001025*p+0.0000545*t := by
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

private def initial : Box := ⟨0,75,0,75⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate : verify 30 initial = true := by decide +kernel

theorem cap76Scalar (d r u a p t z : ℝ)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hur : u ≤ r) (hr : r ≤ 75)
    (hd : d ≤ 75) (hd' : d ≤ 40*r-39*u)
    (single : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 40 ∧ m ≤ u ∧ m ≤ r ∧ u ≤ 0.134*r+0.866*m ∧ d ≤ m+(40-m)*(r-m))
    (h1 : r ≤ 14.66+7*u) (h2 : r ≤ 12.26+11.1*u)
    (hp : max 0 (r-1)*u ≤ p) (ht : max 0 (r-2)*p ≤ t)
    (tan : ∀ v ∈ chart, (1+(v.1:ℝ))*40-d-0.551314*r-((v.1:ℝ)-0.551314)*u ≤ (v.2:ℝ)*a)
    (one : z ≤ 1) (bin : ∀ y : ℕ, y ≤ 10240 → (y:ℝ)/1024 ≤ a → z ≤ (mass y:ℝ)) :
    z ≤ 0.067+0.001025*p+0.0000545*t := by
  apply verify_sound (d:=d) (r:=r) (u:=u) (a:=a) (p:=p) (t:=t)
    ⟨hu,ha,hur,hd,hd',single,h1,h2,hp,ht,tan,one,bin⟩ 30 initial (by decide) _ certificate
  simpa [Inside,initial] using And.intro hu (And.intro (hur.trans hr) (And.intro (hu.trans hur) hr))

end TriangleFreeTransition.Cap76Cover
