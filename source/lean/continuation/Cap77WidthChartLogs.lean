import Cap77WidthChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TriangleFreeTransition.Cap77WidthChart
open Finset

/-- The two rational bounds before reducing the argument by powers of two. -/
def logBase (x : ℚ) : ℚ × ℚ :=
  let t := (x-1)/(x+1)
  let a := 2*∑ j ∈ range 15, t^(2*j+1)/(2*(j:ℚ)+1)
  (a,a+2*t^31/(1-t*t))

def logPositive : ℕ → ℚ → ℚ × ℚ
  | 0, x => logBase x
  | k+1, x => if x > 2 then
      let a := logPositive k (x/2)
      let b := logBase 2
      (a.1+b.1,a.2+b.2)
    else logBase x

def logPair (x : ℚ) : ℚ × ℚ :=
  if x < 1 then
    let a := logPositive 8 (1/x)
    (-a.2,-a.1)
  else logPositive 8 x

def LogEncloses (x : ℚ) (a : ℚ × ℚ) : Prop :=
  (a.1:ℝ) ≤ Real.log x ∧ Real.log x ≤ (a.2:ℝ)

private theorem baseEncloses (z : ℚ) (positive : 1 ≤ z) : LogEncloses z (logBase z) := by
  let t : ℝ := ((z:ℝ)-1)/(z+1)
  have hz : (1:ℝ) ≤ z := by exact_mod_cast positive
  have den : (0:ℝ) < z+1 := by linarith
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz) den.le
  have h1 : t < 1 := (div_lt_one den).mpr (by linarith)
  have id : (1+t)/(1-t) = z := by dsimp only [t]; field_simp; ring
  have lo := Real.sum_range_le_log_div h0 h1 15
  have hi := Real.log_div_le_sum_range_add h0 h1 15
  rw [id] at lo hi
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_two] at hi
  unfold LogEncloses logBase
  push_cast
  change 2*(∑ j ∈ range 15, t^(2*j+1)/(2*(j:ℝ)+1)) ≤ Real.log (z:ℝ) ∧
    Real.log (z:ℝ) ≤ 2*(∑ j ∈ range 15, t^(2*j+1)/(2*(j:ℝ)+1))+2*t^31/(1-t*t)
  rw [show 2*t^31/(1-t*t) = 2*(t^31/(1-t*t)) by ring]
  constructor <;> linarith only [lo,hi]

private theorem posEncloses (k : ℕ) (x : ℚ) (hx : 1 ≤ x) : LogEncloses x (logPositive k x) := by
  induction k generalizing x with
  | zero => exact baseEncloses x hx
  | succ k ih =>
    rw [logPositive]
    split
    · rename_i big
      have a := ih (x/2) (by linarith)
      have d := baseEncloses 2 (by decide)
      have xpos : (0:ℝ) < x := by exact_mod_cast (show (0:ℚ) < x by linarith)
      unfold LogEncloses at a d ⊢
      push_cast at a d ⊢
      rw [Real.log_div xpos.ne' (by norm_num)] at a
      exact ⟨by linarith only [a.1,d.1],by linarith only [a.2,d.2]⟩
    · exact baseEncloses x hx

theorem logPairSound {x : ℚ} (hx : 0 < x) : LogEncloses x (logPair x) := by
  rw [logPair]
  split
  · rename_i small
    have b := posEncloses 8 (1/x) ((one_le_div hx).2 small.le)
    unfold LogEncloses at b ⊢
    push_cast at b ⊢
    simp only [one_div,Real.log_inv] at b ⊢
    exact ⟨by linarith only [b.2],by linarith only [b.1]⟩
  · rename_i big
    exact posEncloses 8 x (not_lt.mp big)

def rowLogCheck (k : ℕ) : Bool :=
  let s : ℚ := (k+2:ℕ)
  let row := rowTicks[k]!
  let co := logPair (s/(s-1))
  let ga := logPair (1+2/s)
  decide ((row.logCostLo:ℚ)/scale ≤ s*co.1) &&
  decide (s*co.2 ≤ (row.logCostHi:ℚ)/scale) &&
  decide ((row.logGainLo:ℚ)/scale ≤ ga.1)

def witnessLogCheck (w : Witness) : Bool :=
  if w.theta = 0 then decide (0 ≤ w.logThetaUpper)
  else decide ((logPair ((w.theta:ℚ)/1000000)).2 ≤ (w.logThetaUpper:ℚ)/scale)

def logCheck : Tree → Bool
  | .leaf w => witnessLogCheck w
  | .fork t u => logCheck t && logCheck u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem logTable : (List.range 39).all rowLogCheck = true ∧
    (logPair (61/41)).2 ≤ (normLogUpperTick:ℚ)/scale := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tangentTable : logCheck certificate = true := by decide +kernel

theorem rowLogs {k : ℕ} (hk : k < 39) :
    let s : ℝ := (k+2:ℕ)
    let row := rowTicks[k]!
    (row.logCostLo:ℝ)/scale ≤ s*Real.log (s/(s-1)) ∧
    s*Real.log (s/(s-1)) ≤ (row.logCostHi:ℝ)/scale ∧
    (row.logGainLo:ℝ)/scale ≤ Real.log (1+2/s) := by
  have ok := List.all_eq_true.mp logTable.1 k (List.mem_range.mpr hk)
  simp only [rowLogCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  let s : ℚ := (k+2:ℕ)
  have hs : 1 < s := by dsimp [s]; exact_mod_cast (by omega : 1 < k + 2)
  have co := logPairSound (x := s/(s-1)) (by positivity)
  have ga := logPairSound (x := 1+2/s) (by positivity)
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  have hsr : (0:ℝ) ≤ s := by exact_mod_cast (show (0:ℚ) ≤ s by linarith)
  have lo := mul_le_mul_of_nonneg_left co.1 hsr
  have hi := mul_le_mul_of_nonneg_left co.2 hsr
  have o1 : ((rowTicks[k]!).logCostLo:ℚ)/scale ≤ s*(logPair (s/(s-1))).1 := ok.1.1
  have o2 : s*(logPair (s/(s-1))).2 ≤ ((rowTicks[k]!).logCostHi:ℚ)/scale := ok.1.2
  have c1 : (((rowTicks[k]!).logCostLo:ℤ):ℝ)/scale ≤ (s:ℝ)*(logPair (s/(s-1))).1 := by exact_mod_cast o1
  have c2 : (s:ℝ)*(logPair (s/(s-1))).2 ≤ (((rowTicks[k]!).logCostHi:ℤ):ℝ)/scale := by exact_mod_cast o2
  have g1 : (((rowTicks[k]!).logGainLo:ℤ):ℝ)/scale ≤ ((logPair (1+2/s)).1:ℝ) := by exact_mod_cast ok.2
  have all := And.intro (c1.trans lo) (And.intro (hi.trans c2) (g1.trans ga.1))
  simpa [s] using all

theorem normLog : Real.log ((61:ℝ)/41) ≤ (normLogUpperTick:ℝ)/scale := by
  have base := (logPairSound (x := 61/41) (by norm_num)).2
  have cert : ((logPair (61/41)).2:ℝ) ≤ (normLogUpperTick:ℝ)/scale := by exact_mod_cast logTable.2
  simpa using base.trans cert

private theorem witnessLog {b z : Box} {t : Tree} {w : Witness} (path : Reaches b t z w)
    (ok : logCheck t = true) : witnessLogCheck w = true := by
  induction path with
  | here => exact ok
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem tangentLog {z : Box} {w : Witness} (path : Reaches initial certificate z w) :
    Real.log ((w.theta:ℝ)/1000000) ≤ (w.logThetaUpper:ℝ)/scale := by
  have cert := witnessLog path tangentTable
  by_cases van : w.theta = 0
  · simp [witnessLogCheck,van] at cert
    simp [van,div_nonneg (by exact_mod_cast cert : (0:ℝ) ≤ w.logThetaUpper) (by positivity : (0:ℝ) ≤ scale)]
  · simp [witnessLogCheck,van] at cert
    have pos : (0:ℚ) < (w.theta:ℚ)/1000000 := by positivity
    have base := (logPairSound pos).2
    have up : ((logPair ((w.theta:ℚ)/1000000)).2:ℝ) ≤ (w.logThetaUpper:ℝ)/scale := by exact_mod_cast cert
    simpa using base.trans up

private def firstWitness : Annotated → Witness
  | .leaf _ w => w
  | .fork _ t _ => firstWitness t

private def reverseRoot : Annotated → Annotated
  | .leaf b w => .leaf b w
  | .fork b t u => .fork b u t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first numerical witness does not cover the full input rectangle.
Swapping the two certified children also fails the deterministic split test. -/
theorem negativeControls :
    leafCheck initial (firstWitness chartSource) = false ∧
    checkedTree (reverseRoot chartSource) = false := by decide +kernel

end TriangleFreeTransition.Cap77WidthChart
