import Cap77WidthChartTiles
import Mathlib.Tactic

namespace TriangleFreeTransition.Cap77WidthChart

def initial : Box := ⟨19/10,38,76,106⟩

def Inside (b : Box) (r c : ℝ) : Prop :=
  (b.rl : ℝ) ≤ r ∧ r ≤ b.rh ∧ (b.cl : ℝ) ≤ c ∧ c ≤ b.ch

/-- A leaf is reached precisely by the prescribed deterministic subdivisions. -/
inductive Reaches : Box → Tree → Box → Witness → Prop
  | here (b w) : Reaches b (.leaf w) b w
  | left {b t u z w} (h : Reaches (split b).1 t z w) : Reaches b (.fork t u) z w
  | right {b t u z w} (h : Reaches (split b).2 u z w) : Reaches b (.fork t u) z w

def lower (b : Box) (w : Witness) (k : ℕ) : ℚ :=
  let s : ℕ := k+2
  let x : ℚ := 1/(s:ℚ)
  let y : ℚ := (markNat s:ℚ)*x/1000000
  let a : ℚ := (w.alpha:ℚ)/100000000
  let d : ℚ := (w.beta:ℚ)/100000000
  let t : ℚ := (w.theta:ℚ)/1000000
  let row := rowTicks[k]!
  let tangent := t*(1-76*(normLogUpperTick:ℚ)/scale-(w.logThetaUpper:ℚ)/scale)/2000
  let rowCost := y*(0.00368919+0.001237*(b.rl-x)+0.000004*((b.rl-x)^2-b.rh/2+x^2))
    +t*(row.logGainLo:ℚ)/scale/2000-a*x-max (d*(row.logCostLo:ℚ)/scale) (d*(row.logCostHi:ℚ)/scale)
  0.07575+tangent+min (a*b.rl) (a*b.rh)+min (d*b.cl) (d*b.ch)+76*rowCost

private theorem fastNumerator_eq (a : ℕ) : fastNumerator a = numerator a := by
  simp only [fastNumerator,numerator,Nat.choose_eq_descFactorial_div_factorial]

private theorem polySound {t : ℚ} {a : ℕ} (h : polyCompare t a) :
    39*((a:ℚ)/scale) ≤ 40*t^256 := by
  have d : (0:ℚ) < t.den := by exact_mod_cast t.den_pos
  have ds : (0:ℚ) < scale := by norm_num [scale]
  have raw : (39:ℚ)*a*(t.den:ℚ)^256 ≤ 40*(scale:ℚ)*(t.num:ℚ)^256 := by
    exact_mod_cast (show (39:ℤ)*a*(t.den:ℤ)^256 ≤ 40*(scale:ℤ)*t.num^256 from h)
  conv_rhs => rw [← t.num_div_den,div_pow]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ ds (pow_pos d 256)]
  linarith only [raw]

def leafCheck (b : Box) (w : Witness) : Bool :=
  leafHead b w && (List.range 39).all (fun k => decide (upper w ≤ lower b w k))

def check : Box → Tree → Bool
  | b,.leaf w => leafCheck b w
  | b,.fork l r => check (split b).1 l && check (split b).2 r

def leafCount : Tree → ℕ
  | .leaf _ => 1
  | .fork t u => leafCount t + leafCount u

theorem splitCover {b : Box} {r c : ℝ} (h : Inside b r c) :
    Inside (split b).1 r c ∨ Inside (split b).2 r c := by
  obtain ⟨rl,rh,cl,ch⟩ := h
  unfold split
  split
  · by_cases low : c ≤ (((b.cl+b.ch)/2:ℚ):ℝ)
    · exact Or.inl ⟨rl,rh,cl,low⟩
    · exact Or.inr ⟨rl,rh,(not_le.mp low).le,ch⟩
  · by_cases low : r ≤ (((b.rl+b.rh)/2:ℚ):ℝ)
    · exact Or.inl ⟨rl,low,cl,ch⟩
    · exact Or.inr ⟨(not_le.mp low).le,rh,cl,ch⟩

theorem coverOfCheck (t : Tree) (b : Box) {r c : ℝ} (inside : Inside b r c)
    (ok : check b t = true) : ∃ z w, Reaches b t z w ∧ Inside z r c ∧ leafCheck z w = true := by
  induction t generalizing b with
  | leaf w => exact ⟨b,w,.here b w,inside,ok⟩
  | fork t u l r' =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rcases splitCover inside with low | high
    · obtain ⟨z,w,path,contains,good⟩ := l (split b).1 low left
      exact ⟨z,w,.left path,contains,good⟩
    · obtain ⟨z,w,path,contains,good⟩ := r' (split b).2 high right
      exact ⟨z,w,.right path,contains,good⟩

theorem leafSound {b : Box} {w : Witness} (ok : leafCheck b w = true) :
    prob w ≤ 1 ∧ 0 ≤ taylor b.ch ∧ 39*prob w ≤ 40*taylor b.ch^256 ∧
    bernstein w ≤ upper w ∧ ∀ k : ℕ, k < 39 → upper w ≤ lower b w k := by
  simp only [leafCheck,leafHead,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨range,poly⟩,bound⟩,mass⟩,pay⟩ := ok
  rw [fastNumerator_eq] at mass
  refine ⟨?_,poly,polySound bound,?_,pay⟩
  · unfold prob
    exact (div_le_one (by decide : (0:ℚ) < scale)).2 (by exact_mod_cast range)
  · unfold bernstein upper
    have real : (numerator w.prob:ℚ) ≤ (w.markUpper:ℚ)*1000000*(scale:ℚ)^38 := by exact_mod_cast mass
    apply (div_le_iff₀ (by norm_num [scale] : (0:ℚ) < 1000000*(scale:ℚ)^39)).2
    calc _ ≤ _ := real
         _ = _ := by norm_num [scale]; ring

private theorem rowMarginSound (b : BoxTicks) (w : Witness) (k : ℕ) (h : 0 ≤ rowMargin b w k) :
    upper w ≤ lower (unpack b) w k := by
  have endpoint (e u v : ℚ) : min (e/100000000*(u/81920)) (e/100000000*(v/81920)) =
      min (e*u) (e*v)/(100000000*81920) := by
    rw [div_mul_div_comm,div_mul_div_comm,min_div_div_right (by norm_num)]
  have costEnd (e u v : ℚ) : max (e/100000000*u/1000000000000) (e/100000000*v/1000000000000) =
      max (e*u) (e*v)/(100000000*1000000000000) := by
    have one (x : ℚ) : e/100000000*x/1000000000000 = e*x/(100000000*1000000000000) := by ring
    rw [one,one,max_div_div_right (by norm_num)]
  let den : ℚ := 2000000000000000000000*81920^2*(k+2:ℚ)^3
  have pos : 0 < den := by dsimp [den]; positivity
  have id : (rowMargin b w k:ℚ) = (lower (unpack b) w k-upper w)*den := by
    dsimp [rowMargin,lower,unpack,upper,den,scale]
    push_cast
    rw [endpoint,endpoint,costEnd]
    have hs : (k+2:ℚ) ≠ 0 := by positivity
    field_simp [hs]
    ring
  have raw : (0:ℚ) ≤ (rowMargin b w k:ℚ) := by exact_mod_cast h
  rw [id] at raw
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right pos).mp raw)

private theorem tickLeafSound {b : BoxTicks} {w : Witness} (h : tickLeaf b w = true) :
    leafCheck (unpack b) w = true := by
  simp only [tickLeaf,leafCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,fun k hk => rowMarginSound b w k (h.2 k hk)⟩

private theorem checkedSound (t : Annotated) (h : checkedTree t = true) :
    check (unpack t.box) t.erase = true := by
  induction t with
  | leaf b w => exact tickLeafSound h
  | fork b t u it iu =>
    simp only [checkedTree,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Annotated.box,Annotated.erase,check,h.1.1.1,h.1.1.2,it h.1.2,iu h.2]
    rfl

theorem certified : check initial certificate = true := by
  have root : unpack chartSource.box = initial := by decide +kernel
  exact root ▸ checkedSound chartSource tilesVerified

set_option maxRecDepth 100000 in
theorem dimensions : leafCount certificate = 668 ∧ rowTicks.size = 39 := by decide +kernel

/-- For every real reciprocal total and row cost in the original rectangle,
a genuine leaf bounds the 39-trial binomial at the indicated probability,
and beats it for every integer row width 2 through 40. -/
theorem oneRetained {r c : ℝ} (hr : (19:ℝ)/10 ≤ r) (hr' : r ≤ 38)
    (hc : 76 ≤ c) (hc' : c ≤ 106) :
    ∃ z w, Reaches initial certificate z w ∧ Inside z r c ∧
      prob w ≤ 1 ∧ 0 ≤ taylor z.ch ∧ 39*prob w ≤ 40*taylor z.ch^256 ∧
      bernstein w ≤ upper w ∧ ∀ k : ℕ, k < 39 → upper w ≤ lower z w k := by
  have h : Inside initial r c := by
    simpa [Inside,initial] using (show (19:ℝ)/10 ≤ r ∧ r ≤ 38 ∧ 76 ≤ c ∧ c ≤ 106 from ⟨hr,hr',hc,hc'⟩)
  obtain ⟨z,w,path,bounds,ok⟩ := coverOfCheck certificate initial h certified
  exact ⟨z,w,path,bounds,leafSound ok⟩

end TriangleFreeTransition.Cap77WidthChart
