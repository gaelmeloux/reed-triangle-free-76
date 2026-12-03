import Cap77WidthChartData

namespace TriangleFreeTransition.Cap77WidthChart

def split (b : Box) : Box × Box :=
  if 3*(b.ch-b.cl) > b.rh-b.rl then
    let m := (b.cl+b.ch)/2
    ({b with ch := m}, {b with cl := m})
  else
    let m := (b.rl+b.rh)/2
    ({b with rh := m}, {b with rl := m})

def fastNumerator (a : ℕ) : ℕ :=
  ((List.range 8).map (fun j => markNat j * (Nat.descFactorial 39 j / j.factorial) *
    a^j * (scale-a)^(39-j))).sum

def polyCompare (t : ℚ) (a : ℕ) : Prop :=
  39*(a:ℤ)*(t.den:ℤ)^256 ≤ 40*(scale:ℤ)*t.num^256

instance (t : ℚ) (a : ℕ) : Decidable (polyCompare t a) := inferInstanceAs (Decidable (_ ≤ _))

def leafHead (b : Box) (w : Witness) : Bool :=
  decide (w.prob ≤ scale) &&
  decide (0 ≤ taylor b.ch) &&
  decide (polyCompare (taylor b.ch) w.prob) &&
  decide (fastNumerator w.prob ≤ w.markUpper*1000000*scale^38)

def unpack (b : BoxTicks) : Box :=
  ⟨(b.rl:ℚ)/81920,(b.rh:ℚ)/81920,(b.cl:ℚ)/81920,(b.ch:ℚ)/81920⟩

/-- The lower price minus the rounded mark, multiplied by the common positive
denominator 2·10^21·81920²·s³. Only integer arithmetic is needed at a leaf. -/
def rowMargin (b : BoxTicks) (w : Witness) (k : ℕ) : ℤ :=
  let s : ℤ := (k+2:ℕ)
  let d : ℤ := 81920
  let bs := d^2*s^3
  let l : ℤ := b.rl
  let h : ℤ := b.rh
  let f := l*s-d
  let q := 2*f^2-h*d*s^2+2*d^2
  let fee := 368919*(2*d^2*s^2)+123700*f*(2*d*s)+400*q
  let row := rowTicks[k]!
  151500000000000000000*bs+
    w.theta*(1000000000000-76*normLogUpperTick-w.logThetaUpper)*bs+
    (min (w.alpha*l) (w.alpha*h)+min (w.beta*b.cl) (w.beta*b.ch))*(20000000000000*d*s^3)+
    76*((markNat (k+2):ℤ)*fee*10000000+w.theta*row.logGainLo*bs-
      w.alpha*20000000000000*d^2*s^2-max (w.beta*row.logCostLo) (w.beta*row.logCostHi)*20*bs)-
    w.markUpper*2000000000*bs

def tickLeaf (b : BoxTicks) (w : Witness) : Bool :=
  leafHead (unpack b) w && (List.range 39).all (fun k => decide (0 ≤ rowMargin b w k))

def checkedTree : Annotated → Bool
  | .leaf b w => tickLeaf b w
  | .fork b t u =>
    let halves := split (unpack b)
    decide (halves.1 = unpack t.box) && decide (halves.2 = unpack u.box) &&
    checkedTree t && checkedTree u

private theorem joinChecked {b : BoxTicks} {t u : Annotated}
    (edges : (split (unpack b)).1 = unpack t.box ∧ (split (unpack b)).2 = unpack u.box)
    (l : checkedTree t = true) (r : checkedTree u = true) :
    checkedTree (.fork b t u) = true := by
  simp only [checkedTree,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨edges,l⟩,r⟩

-- Generated subtree proofs follow.
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem proof_node0 : checkedTree node0 = true := (by decide +kernel)
private theorem proof_node1 : checkedTree node1 = true := (by decide +kernel)
private theorem proof_node2 : checkedTree node2 = true := (by decide +kernel)
private theorem proof_node3 : checkedTree node3 = true := (by decide +kernel)
private theorem proof_node4 : checkedTree node4 = true := (by decide +kernel)
private theorem proof_node5 : checkedTree node5 = true := (by decide +kernel)
private theorem proof_node6 : checkedTree node6 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node4 (by decide +kernel)) (joinChecked (by decide +kernel) (by decide +kernel) proof_node5))))
private theorem proof_node7 : checkedTree node7 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node2)) (by decide +kernel)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node3 proof_node6) (by decide +kernel))))
private theorem proof_node8 : checkedTree node8 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node0 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node1 proof_node7))))
private theorem proof_node9 : checkedTree node9 = true := (by decide +kernel)
private theorem proof_node10 : checkedTree node10 = true := (by decide +kernel)
private theorem proof_node11 : checkedTree node11 = true := (by decide +kernel)
private theorem proof_node12 : checkedTree node12 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node9 proof_node10)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node11 (by decide +kernel)))))
private theorem proof_node13 : checkedTree node13 = true := (by decide +kernel)
private theorem proof_node14 : checkedTree node14 = true := (by decide +kernel)
private theorem proof_node15 : checkedTree node15 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node14) (by decide +kernel))) (by decide +kernel))
private theorem proof_node16 : checkedTree node16 = true := (by decide +kernel)
private theorem proof_node17 : checkedTree node17 = true := (by decide +kernel)
private theorem proof_node18 : checkedTree node18 = true := (by decide +kernel)
private theorem proof_node19 : checkedTree node19 = true := (by decide +kernel)
private theorem proof_node20 : checkedTree node20 = true := (by decide +kernel)
private theorem proof_node21 : checkedTree node21 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node16 proof_node17) (joinChecked (by decide +kernel) (by decide +kernel) proof_node18)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node19 proof_node20))) (by decide +kernel))
private theorem proof_node22 : checkedTree node22 = true := (by decide +kernel)
private theorem proof_node23 : checkedTree node23 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node22)) (by decide +kernel)))
private theorem proof_node24 : checkedTree node24 = true := (by decide +kernel)
private theorem proof_node25 : checkedTree node25 = true := (by decide +kernel)
private theorem proof_node26 : checkedTree node26 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node25) (by decide +kernel))) (by decide +kernel))
private theorem proof_node27 : checkedTree node27 = true := (by decide +kernel)
private theorem proof_node28 : checkedTree node28 = true := (by decide +kernel)
private theorem proof_node29 : checkedTree node29 = true := (by decide +kernel)
private theorem proof_node30 : checkedTree node30 = true := (by decide +kernel)
private theorem proof_node31 : checkedTree node31 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node27 (by decide +kernel)) (joinChecked (by decide +kernel) (by decide +kernel) proof_node28)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node29 proof_node30))) (by decide +kernel))
private theorem proof_node32 : checkedTree node32 = true := (by decide +kernel)
private theorem proof_node33 : checkedTree node33 = true := (by decide +kernel)
private theorem proof_node34 : checkedTree node34 = true := (by decide +kernel)
private theorem proof_node35 : checkedTree node35 = true := (by decide +kernel)
private theorem proof_node36 : checkedTree node36 = true := (by decide +kernel)
private theorem proof_node37 : checkedTree node37 = true := (by decide +kernel)
private theorem proof_node38 : checkedTree node38 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node32 (by decide +kernel))) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node33 proof_node34) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node35 proof_node36) (joinChecked (by decide +kernel) (by decide +kernel) proof_node37))))
private theorem proof_node39 : checkedTree node39 = true := (by decide +kernel)
private theorem proof_node40 : checkedTree node40 = true := (by decide +kernel)
private theorem proof_node41 : checkedTree node41 = true := (by decide +kernel)
private theorem proof_node42 : checkedTree node42 = true := (by decide +kernel)
private theorem proof_node43 : checkedTree node43 = true := (by decide +kernel)
private theorem proof_node44 : checkedTree node44 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node39 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node40 proof_node41)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node42 proof_node43))))
private theorem proof_node45 : checkedTree node45 = true := (by decide +kernel)
private theorem proof_node46 : checkedTree node46 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node45) (by decide +kernel))) (by decide +kernel))
private theorem proof_node47 : checkedTree node47 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node23 proof_node24)) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node26 proof_node31) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node38 proof_node44) (joinChecked (by decide +kernel) (by decide +kernel) proof_node46))))
private theorem proof_node48 : checkedTree node48 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node15) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node21 proof_node47) (by decide +kernel))) (by decide +kernel))
private theorem proof_node49 : checkedTree node49 = true := (by decide +kernel)
private theorem proof_node50 : checkedTree node50 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node49 (by decide +kernel))) (by decide +kernel)))
private theorem proof_node51 : checkedTree node51 = true := (by decide +kernel)
private theorem proof_node52 : checkedTree node52 = true := (by decide +kernel)
private theorem proof_node53 : checkedTree node53 = true := (by decide +kernel)
private theorem proof_node54 : checkedTree node54 = true := (by decide +kernel)
private theorem proof_node55 : checkedTree node55 = true := (by decide +kernel)
private theorem proof_node56 : checkedTree node56 = true := (by decide +kernel)
private theorem proof_node57 : checkedTree node57 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node52 proof_node53) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node54 proof_node55) (joinChecked (by decide +kernel) (by decide +kernel) proof_node56))) (by decide +kernel))
private theorem proof_node58 : checkedTree node58 = true := (by decide +kernel)
private theorem proof_node59 : checkedTree node59 = true := (by decide +kernel)
private theorem proof_node60 : checkedTree node60 = true := (by decide +kernel)
private theorem proof_node61 : checkedTree node61 = true := (by decide +kernel)
private theorem proof_node62 : checkedTree node62 = true := (by decide +kernel)
private theorem proof_node63 : checkedTree node63 = true := (by decide +kernel)
private theorem proof_node64 : checkedTree node64 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node58 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node59 proof_node60)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node61 proof_node62))) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node63) (by decide +kernel))))
private theorem proof_node65 : checkedTree node65 = true := (by decide +kernel)
private theorem proof_node66 : checkedTree node66 = true := (by decide +kernel)
private theorem proof_node67 : checkedTree node67 = true := (by decide +kernel)
private theorem proof_node68 : checkedTree node68 = true := (by decide +kernel)
private theorem proof_node69 : checkedTree node69 = true := (by decide +kernel)
private theorem proof_node70 : checkedTree node70 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node65 proof_node66) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node67 proof_node68) (joinChecked (by decide +kernel) (by decide +kernel) proof_node69))))
private theorem proof_node71 : checkedTree node71 = true := (by decide +kernel)
private theorem proof_node72 : checkedTree node72 = true := (by decide +kernel)
private theorem proof_node73 : checkedTree node73 = true := (by decide +kernel)
private theorem proof_node74 : checkedTree node74 = true := (by decide +kernel)
private theorem proof_node75 : checkedTree node75 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node71 proof_node72)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node73 proof_node74))))
private theorem proof_node76 : checkedTree node76 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node50 proof_node51) (joinChecked (by decide +kernel) proof_node57 proof_node64)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node70 proof_node75))))
private theorem proof_node77 : checkedTree node77 = true := (by decide +kernel)
private theorem proof_node78 : checkedTree node78 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node77 (by decide +kernel))) (by decide +kernel)))
private theorem proof_node79 : checkedTree node79 = true := (by decide +kernel)
private theorem proof_node80 : checkedTree node80 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node79) (by decide +kernel))) (by decide +kernel))
private theorem proof_node81 : checkedTree node81 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node80) (by decide +kernel))) (by decide +kernel))
private theorem proof_node82 : checkedTree node82 = true := (by decide +kernel)
private theorem proof_node83 : checkedTree node83 = true := (by decide +kernel)
private theorem proof_node84 : checkedTree node84 = true := (by decide +kernel)
private theorem proof_node85 : checkedTree node85 = true := (by decide +kernel)
private theorem proof_node86 : checkedTree node86 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node82 proof_node83) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node84 (by decide +kernel)) (joinChecked (by decide +kernel) (by decide +kernel) proof_node85))) (by decide +kernel))
private theorem proof_node87 : checkedTree node87 = true := (by decide +kernel)
private theorem proof_node88 : checkedTree node88 = true := (by decide +kernel)
private theorem proof_node89 : checkedTree node89 = true := (by decide +kernel)
private theorem proof_node90 : checkedTree node90 = true := (by decide +kernel)
private theorem proof_node91 : checkedTree node91 = true := (by decide +kernel)
private theorem proof_node92 : checkedTree node92 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node87 proof_node88)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node89 (by decide +kernel)))) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node90 proof_node91) (by decide +kernel))))
private theorem proof_node93 : checkedTree node93 = true := (by decide +kernel)
private theorem proof_node94 : checkedTree node94 = true := (by decide +kernel)
private theorem proof_node95 : checkedTree node95 = true := (by decide +kernel)
private theorem proof_node96 : checkedTree node96 = true := (by decide +kernel)
private theorem proof_node97 : checkedTree node97 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node93 proof_node94) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node95 (by decide +kernel)) (joinChecked (by decide +kernel) (by decide +kernel) proof_node96))))
private theorem proof_node98 : checkedTree node98 = true := (by decide +kernel)
private theorem proof_node99 : checkedTree node99 = true := (by decide +kernel)
private theorem proof_node100 : checkedTree node100 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node98 proof_node99)) (by decide +kernel)))
private theorem proof_node101 : checkedTree node101 = true := (by decide +kernel)
private theorem proof_node102 : checkedTree node102 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node86 proof_node92) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node97 proof_node100) (joinChecked (by decide +kernel) (by decide +kernel) proof_node101))) (by decide +kernel))
private theorem proof_node103 : checkedTree node103 = true := (by decide +kernel)
private theorem proof_node104 : checkedTree node104 = true := (by decide +kernel)
private theorem proof_node105 : checkedTree node105 = true := (by decide +kernel)
private theorem proof_node106 : checkedTree node106 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node105) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private theorem proof_node107 : checkedTree node107 = true := (by decide +kernel)
private theorem proof_node108 : checkedTree node108 = true := (by decide +kernel)
private theorem proof_node109 : checkedTree node109 = true := (by decide +kernel)
private theorem proof_node110 : checkedTree node110 = true := (by decide +kernel)
private theorem proof_node111 : checkedTree node111 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node104 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node106 proof_node107)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node108 proof_node109))) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node110) (by decide +kernel))))
private theorem proof_node112 : checkedTree node112 = true := (by decide +kernel)
private theorem proof_node113 : checkedTree node113 = true := (by decide +kernel)
private theorem proof_node114 : checkedTree node114 = true := (by decide +kernel)
private theorem proof_node115 : checkedTree node115 = true := (by decide +kernel)
private theorem proof_node116 : checkedTree node116 = true := (by decide +kernel)
private theorem proof_node117 : checkedTree node117 = true := (by decide +kernel)
private theorem proof_node118 : checkedTree node118 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node112 (by decide +kernel))) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node113 proof_node114) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node115 proof_node116) (joinChecked (by decide +kernel) (by decide +kernel) proof_node117))))
private theorem proof_node119 : checkedTree node119 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node76 proof_node78) (joinChecked (by decide +kernel) proof_node81 proof_node102)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node103 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node111 proof_node118))) (by decide +kernel))
private theorem proof_node120 : checkedTree node120 = true := (by decide +kernel)
private theorem proof_node121 : checkedTree node121 = true := (by decide +kernel)
private theorem proof_node122 : checkedTree node122 = true := (by decide +kernel)
private theorem proof_node123 : checkedTree node123 = true := (by decide +kernel)
private theorem proof_node124 : checkedTree node124 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node120 proof_node121)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node122 proof_node123))))
private theorem proof_node125 : checkedTree node125 = true := (by decide +kernel)
private theorem proof_node126 : checkedTree node126 = true := (by decide +kernel)
private theorem proof_node127 : checkedTree node127 = true := (by decide +kernel)
private theorem proof_node128 : checkedTree node128 = true := (by decide +kernel)
private theorem proof_node129 : checkedTree node129 = true := (by decide +kernel)
private theorem proof_node130 : checkedTree node130 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node124 proof_node125)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node126 (by decide +kernel)))) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node127) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node128 proof_node129) (by decide +kernel))))
private theorem proof_node131 : checkedTree node131 = true := (by decide +kernel)
private theorem proof_node132 : checkedTree node132 = true := (by decide +kernel)
private theorem proof_node133 : checkedTree node133 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node131 proof_node132) (by decide +kernel)) (by decide +kernel)))
private theorem proof_node134 : checkedTree node134 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node12 proof_node13) (joinChecked (by decide +kernel) proof_node48 proof_node119)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node130 proof_node133))))
private theorem proof_node135 : checkedTree node135 = true := (by decide +kernel)
private theorem proof_node136 : checkedTree node136 = true := (by decide +kernel)
private theorem proof_node137 : checkedTree node137 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node135 proof_node136)) (by decide +kernel)))
private theorem proof_node138 : checkedTree node138 = true := (by decide +kernel)
private theorem proof_node139 : checkedTree node139 = true := (by decide +kernel)
private theorem proof_node140 : checkedTree node140 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node134 proof_node137)) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node138 proof_node139))))
private theorem proof_node141 : checkedTree node141 = true := (by decide +kernel)
private theorem proof_node142 : checkedTree node142 = true := (by decide +kernel)
private theorem proof_node143 : checkedTree node143 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node141 proof_node142) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private theorem proof_node144 : checkedTree node144 = true := (by decide +kernel)
private theorem proof_node145 : checkedTree node145 = true := (by decide +kernel)
private theorem proof_node146 : checkedTree node146 = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) proof_node143) (by decide +kernel)) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node144 proof_node145) (by decide +kernel))) (by decide +kernel))
private theorem proof_node147 : checkedTree node147 = true := (by decide +kernel)
private theorem proof_node148 : checkedTree node148 = true := (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) proof_node147 (by decide +kernel))) (by decide +kernel)))
private theorem proof_node149 : checkedTree node149 = true := (by decide +kernel)
private theorem proof_node150 : checkedTree node150 = true := (by decide +kernel)
theorem tilesVerified : checkedTree chartSource = true := (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node8 proof_node140) (joinChecked (by decide +kernel) (by decide +kernel) proof_node146))) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) (joinChecked (by decide +kernel) proof_node148 (by decide +kernel)) (joinChecked (by decide +kernel) proof_node149 proof_node150)) (by decide +kernel)))

end TriangleFreeTransition.Cap77WidthChart
