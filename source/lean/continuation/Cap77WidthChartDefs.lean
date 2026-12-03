import Mathlib.Tactic

namespace TriangleFreeTransition.Cap77WidthChart

structure Witness where
  alpha : Int
  beta : Int
  theta : Nat
  logThetaUpper : Int
  prob : Nat
  markUpper : Nat
  deriving Inhabited

structure Box where
  rl : ℚ
  rh : ℚ
  cl : ℚ
  ch : ℚ
  deriving DecidableEq

def scale : ℕ := 1000000000000

def prob (w : Witness) : ℚ := (w.prob : ℚ)/scale

def upper (w : Witness) : ℚ := (w.markUpper : ℚ)/scale

def taylor (c : ℚ) : ℚ :=
  let x := c/10240
  1-x+x^2/2-x^3/6+x^4/24-x^5/120

def markNat : ℕ → ℕ
  | 0 => 1866116 | 1 => 1000000 | 2 => 133884 | 3 => 59219 | 4 => 31221
  | 5 => 16503 | 6 => 7420 | 7 => 2358 | _ => 0

/-- The integer numerator of the 39-trial Bernstein polynomial at a/10^12.
All coefficients at j greater than seven vanish. -/
def numerator (a : ℕ) : ℕ :=
  ((List.range 8).map (fun j => markNat j * (Nat.choose 39 j) * a^j * (scale-a)^(39-j))).sum

def bernstein (w : Witness) : ℚ :=
  (numerator w.prob : ℚ)/(1000000*(scale:ℚ)^39)

end TriangleFreeTransition.Cap77WidthChart
