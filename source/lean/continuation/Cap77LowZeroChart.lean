import Cap77WidthChart

namespace TriangleFreeTransition.Cap77LowZeroChart
open Cap77WidthChart

def initial : Box := ⟨33/40, 75/2, 33, 105⟩

def head (b : Box) (v : Witness) : ℚ :=
  let a := (v.alpha:ℚ)/100000000
  let d := (v.beta:ℚ)/100000000
  0.0725 + min (a*b.rl) (a*b.rh) + min (d*b.cl) (d*b.ch)

def rowPrice (b : Box) (v : Witness) (k : ℕ) : ℚ :=
  let s : ℕ := k+2
  let x : ℚ := 1/(s:ℚ)
  let y : ℚ := (markNat s:ℚ)*x/1000000
  let a : ℚ := (v.alpha:ℚ)/100000000
  let d : ℚ := (v.beta:ℚ)/100000000
  let e := rowTicks[k]!
  y*(0.0057+0.001237*(b.rl-x)+0.000004*((b.rl-x)^2-b.rh/2+x^2)) - a*x -
    max (d*(e.logCostLo:ℚ)/scale) (d*(e.logCostHi:ℚ)/scale)

/-- Besides every actual width, the check includes a dummy row with zero fees,
    reciprocal, and logarithmic cost, accounting for all degrees below 75. -/
def leaf (b : Box) (v : Witness) : Bool :=
  leafHead b v && decide ((1:ℚ)/2 ≤ b.rl) && decide (upper v ≤ head b v) &&
    (List.range 39).all (fun k => decide (upper v ≤ head b v + 75*rowPrice b v k))

def checked : Box → Tree → Bool
  | b, .leaf v => leaf b v
  | b, .fork l r => checked (split b).1 l && checked (split b).2 r

def tickScale : ℕ := 655360

def unpackLow (b : BoxTicks) : Box :=
  ⟨(b.rl:ℚ)/tickScale,(b.rh:ℚ)/tickScale,(b.cl:ℚ)/tickScale,(b.ch:ℚ)/tickScale⟩

def endpoints (b : BoxTicks) (w : Witness) : ℤ :=
  min (w.alpha*b.rl) (w.alpha*b.rh) + min (w.beta*b.cl) (w.beta*b.ch)

def headMargin (b : BoxTicks) (w : Witness) : ℤ :=
  (145000000000000000000-(w.markUpper:ℤ)*2000000000)*tickScale + endpoints b w*20000000000000

/-- The row comparison, with both sides multiplied by 2·10²¹·tickScale²·s³. -/
def rowMargin (b : BoxTicks) (w : Witness) (k : ℕ) : ℤ :=
  let s : ℤ := (k+2:ℕ)
  let d : ℤ := tickScale
  let bs := d^2*s^3
  let f := (b.rl:ℤ)*s-d
  let q := 2*f^2-(b.rh:ℤ)*d*s^2+2*d^2
  let fee := 570000*(2*d^2*s^2)+123700*f*(2*d*s)+400*q
  let row := rowTicks[k]!
  headMargin b w*d*s^3 + 75*((markNat (k+2):ℤ)*fee*10000000 -
    w.alpha*20000000000000*d^2*s^2-max (w.beta*row.logCostLo) (w.beta*row.logCostHi)*20*bs)

def tickLeaf (b : BoxTicks) (w : Witness) : Bool :=
  leafHead (unpackLow b) w && decide (tickScale ≤ 2*b.rl) && decide (0 ≤ headMargin b w) &&
    (List.range 39).all (fun k => decide (0 ≤ rowMargin b w k))

def checkedTicks : Annotated → Bool
  | .leaf b w => tickLeaf b w
  | .fork b t u =>
    let halves := split (unpackLow b)
    decide (halves.1 = unpackLow t.box) && decide (halves.2 = unpackLow u.box) &&
    checkedTicks t && checkedTicks u

private theorem join {b : BoxTicks} {t u : Annotated}
    (edges : (split (unpackLow b)).1 = unpackLow t.box ∧ (split (unpackLow b)).2 = unpackLow u.box)
    (l : checkedTicks t = true) (r : checkedTicks u = true) : checkedTicks (.fork b t u) = true := by
  simp only [checkedTicks,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨edges,l⟩,r⟩

private theorem minCast (e u v : ℚ) : min (e/100000000*(u/655360)) (e/100000000*(v/655360)) =
    min (e*u) (e*v)/(100000000*655360) := by
  rw [div_mul_div_comm,div_mul_div_comm,min_div_div_right (by norm_num)]

private theorem headMarginSound (b : BoxTicks) (w : Witness) (h : 0 ≤ headMargin b w) :
    upper w ≤ head (unpackLow b) w := by
  have id : (headMargin b w:ℚ) = (head (unpackLow b) w-upper w)*(2*10^21*655360) := by
    dsimp [headMargin,head,unpackLow,upper,endpoints,scale,tickScale]
    push_cast
    rw [minCast,minCast]
    ring
  have raw : (0:ℚ) ≤ (headMargin b w:ℚ) := by exact_mod_cast h
  rw [id] at raw
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (by positivity)).mp raw)

private theorem rowMarginSound (b : BoxTicks) (w : Witness) (k : ℕ) (h : 0 ≤ rowMargin b w k) :
    upper w ≤ head (unpackLow b) w + 75*rowPrice (unpackLow b) w k := by
  have costEnd (e u v : ℚ) : max (e/100000000*u/1000000000000) (e/100000000*v/1000000000000) =
      max (e*u) (e*v)/(100000000*1000000000000) := by
    have one (x : ℚ) : e/100000000*x/1000000000000 = e*x/(100000000*1000000000000) := by ring
    rw [one,one,max_div_div_right (by norm_num)]
  let den : ℚ := 2000000000000000000000*655360^2*(k+2:ℚ)^3
  have pos : 0 < den := by dsimp [den]; positivity
  have id : (rowMargin b w k:ℚ) = (head (unpackLow b) w + 75*rowPrice (unpackLow b) w k-upper w)*den := by
    dsimp [rowMargin,headMargin,head,rowPrice,unpackLow,upper,den,scale,endpoints,tickScale]
    push_cast
    rw [minCast,minCast,costEnd]
    have hs : (k+2:ℚ) ≠ 0 := by positivity
    field_simp [hs]
    ring
  have raw : (0:ℚ) ≤ (rowMargin b w k:ℚ) := by exact_mod_cast h
  rw [id] at raw
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right pos).mp raw)

private theorem tickLeafSound {b : BoxTicks} {w : Witness} (h : tickLeaf b w = true) : leaf (unpackLow b) w = true := by
  simp only [tickLeaf,leaf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h ⊢
  obtain ⟨⟨⟨poly, left⟩, dummy⟩, payment⟩ := h
  have i : (655360:ℕ) ≤ 2*b.rl := left
  have q : (655360:ℚ) ≤ 2*(b.rl:ℚ) := by exact_mod_cast i
  refine ⟨⟨⟨poly,?_⟩,headMarginSound b w dummy⟩,fun k hk => rowMarginSound b w k (payment k hk)⟩
  change (1:ℚ)/2 ≤ (b.rl:ℚ)/655360
  linarith only [q]

private theorem checkedSound (t : Annotated) (h : checkedTicks t = true) : checked (unpackLow t.box) t.erase = true := by
  induction t with
  | leaf b w => exact tickLeafSound h
  | fork b t u it iu =>
    simp only [checkedTicks,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Annotated.box,Annotated.erase,checked,h.1.1.1,h.1.1.2,it h.1.2,iu h.2]
    rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

-- Generated chart follows.
private def node0 : Annotated := (.fork ⟨9553920, 12558336, 55541760, 56279040⟩ (.fork ⟨9553920, 11056128, 55541760, 56279040⟩ (.leaf ⟨9553920, 11056128, 55541760, 55910400⟩ ⟨0,310883,0,0,121542085674,78032902018⟩) (.leaf ⟨9553920, 11056128, 55910400, 56279040⟩ ⟨(-783259),1429487,0,0,119844861670,81881828003⟩)) (.leaf ⟨11056128, 12558336, 55541760, 56279040⟩ ⟨245738,0,0,0,119844861670,81881828003⟩))
private theorem check_node0 : checkedTicks node0 = true := (by decide +kernel)

private def node3 : Annotated := (.fork ⟨9553920, 12558336, 56279040, 57016320⟩ (.leaf ⟨9553920, 11056128, 56279040, 57016320⟩ ⟨(-786765),1433375,0,0,116521183251,89988013414⟩) (.fork ⟨11056128, 12558336, 56279040, 57016320⟩ (.leaf ⟨11056128, 12558336, 56279040, 56647680⟩ ⟨0,350949,0,0,118171337847,85866245635⟩) (.fork ⟨11056128, 12558336, 56647680, 57016320⟩ (.leaf ⟨11056128, 11807232, 56647680, 57016320⟩ ⟨(-890456),1621539,0,0,116521183251,89988013414⟩) (.leaf ⟨11807232, 12558336, 56647680, 57016320⟩ ⟨0,521813,0,0,116521183251,89988013414⟩))))
private theorem check_node3 : checkedTicks node3 = true := (by decide +kernel)

private def node6 : Annotated := (.fork ⟨6549504, 12558336, 54067200, 57016320⟩ (.leaf ⟨6549504, 12558336, 54067200, 55541760⟩ ⟨0,171778,0,0,123263345497,74317498681⟩) (.fork ⟨6549504, 12558336, 55541760, 57016320⟩ (.leaf ⟨6549504, 9553920, 55541760, 57016320⟩ ⟨(-615022),1100515,0,0,116521183251,89988013414⟩) (.fork ⟨9553920, 12558336, 55541760, 57016320⟩ node0 node3)))
private theorem check_node6 : checkedTicks node6 = true := (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) check_node0 check_node3)))

private def node9 : Annotated := (.fork ⟨540672, 24576000, 51118080, 57016320⟩ (.fork ⟨540672, 12558336, 51118080, 57016320⟩ (.leaf ⟨540672, 12558336, 51118080, 54067200⟩ ⟨0,0,0,0,130395623520,60748175342⟩) (.fork ⟨540672, 12558336, 54067200, 57016320⟩ (.leaf ⟨540672, 6549504, 54067200, 57016320⟩ ⟨(-7864799354),10000000000,0,0,116521183251,89988013414⟩) node6)) (.leaf ⟨12558336, 24576000, 51118080, 57016320⟩ ⟨433359,0,0,0,116521183251,89988013414⟩))
private theorem check_node9 : checkedTicks node9 = true := (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node6)) (by decide +kernel))

private def node12 : Annotated := (.fork ⟨9553920, 12558336, 57016320, 57753600⟩ (.leaf ⟨9553920, 11056128, 57016320, 57753600⟩ ⟨(-826464),1478638,0,0,113289680984,98650450298⟩) (.fork ⟨11056128, 12558336, 57016320, 57753600⟩ (.leaf ⟨11056128, 12558336, 57016320, 57384960⟩ ⟨(-886820),1617454,0,0,114894071554,94248874182⟩) (.leaf ⟨11056128, 12558336, 57384960, 57753600⟩ ⟨(-890380),1621401,0,0,113289680984,98650450298⟩)))
private theorem check_node12 : checkedTicks node12 = true := (by decide +kernel)

private def node15 : Annotated := (.fork ⟨6549504, 12558336, 57016320, 59965440⟩ (.fork ⟨6549504, 12558336, 57016320, 58490880⟩ (.leaf ⟨6549504, 9553920, 57016320, 58490880⟩ ⟨(-7864634569),10000000000,0,0,110147798532,107881608820⟩) (.fork ⟨9553920, 12558336, 57016320, 58490880⟩ node12 (.leaf ⟨9553920, 12558336, 57753600, 58490880⟩ ⟨(-826305),1478353,0,0,110147798532,107881608820⟩))) (.fork ⟨6549504, 12558336, 58490880, 59965440⟩ (.leaf ⟨6549504, 9553920, 58490880, 59965440⟩ ⟨(-7864634569),10000000000,0,0,104123020235,128089533167⟩) (.fork ⟨9553920, 12558336, 58490880, 59965440⟩ (.leaf ⟨9553920, 12558336, 58490880, 59228160⟩ ⟨(-826305),1478353,0,0,107093050453,117691894880⟩) (.leaf ⟨9553920, 12558336, 59228160, 59965440⟩ ⟨(-7864548686),10000000000,0,0,104123020235,128089533167⟩))))
private theorem check_node15 : checkedTicks node15 = true := (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) check_node12 (by decide +kernel))) (by decide +kernel))

private def node18 : Annotated := (.fork ⟨12558336, 13309440, 57016320, 57384960⟩ (.leaf ⟨12558336, 13309440, 57016320, 57200640⟩ ⟨0,550570,0,0,115704767257,92100952898⟩) (.leaf ⟨12558336, 13309440, 57200640, 57384960⟩ ⟨0,550570,0,0,114894071554,94248874182⟩))
private theorem check_node18 : checkedTicks node18 = true := (by decide +kernel)

private def node21 : Annotated := (.fork ⟨12558336, 13309440, 57384960, 57753600⟩ (.leaf ⟨12558336, 13309440, 57384960, 57569280⟩ ⟨(-986245),1802143,0,0,114089056063,96431976255⟩) (.leaf ⟨12558336, 13309440, 57569280, 57753600⟩ ⟨(-991861),1808103,0,0,113289680984,98650450298⟩))
private theorem check_node21 : checkedTicks node21 = true := (by decide +kernel)

private def node24 : Annotated := (.fork ⟨13309440, 14060544, 57384960, 57753600⟩ (.leaf ⟨13309440, 14060544, 57384960, 57569280⟩ ⟨0,579518,0,0,114089056063,96431976255⟩) (.leaf ⟨13309440, 14060544, 57569280, 57753600⟩ ⟨0,579518,0,0,113289680984,98650450298⟩))
private theorem check_node24 : checkedTicks node24 = true := (by decide +kernel)

private def node27 : Annotated := (.fork ⟨12558336, 15562752, 57016320, 57753600⟩ (.fork ⟨12558336, 14060544, 57016320, 57753600⟩ (.fork ⟨12558336, 14060544, 57016320, 57384960⟩ node18 (.leaf ⟨13309440, 14060544, 57016320, 57384960⟩ ⟨456663,0,0,0,114894071554,94248874182⟩)) (.fork ⟨12558336, 14060544, 57384960, 57753600⟩ node21 node24)) (.leaf ⟨14060544, 15562752, 57016320, 57753600⟩ ⟨556935,(-98150),0,0,113289680984,98650450298⟩))
private theorem check_node27 : checkedTicks node27 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node18 (by decide +kernel)) (join (by decide +kernel) check_node21 check_node24)) (by decide +kernel))

private def node30 : Annotated := (.fork ⟨13309440, 14060544, 57753600, 58122240⟩ (.leaf ⟨13309440, 14060544, 57753600, 57937920⟩ ⟨0,579518,0,0,112495906797,100904479537⟩) (.leaf ⟨13309440, 14060544, 57937920, 58122240⟩ ⟨0,579518,0,0,111707694260,103194239121⟩))
private theorem check_node30 : checkedTicks node30 = true := (by decide +kernel)

private def node33 : Annotated := (.fork ⟨14060544, 14811648, 58122240, 58490880⟩ (.leaf ⟨14060544, 14811648, 58122240, 58306560⟩ ⟨0,608657,0,0,110925004403,105519896005⟩) (.leaf ⟨14060544, 14811648, 58306560, 58490880⟩ ⟨0,608657,0,0,110147798532,107881608820⟩))
private theorem check_node33 : checkedTicks node33 = true := (by decide +kernel)

private def node36 : Annotated := (.fork ⟨12558336, 15562752, 57753600, 58490880⟩ (.fork ⟨12558336, 14060544, 57753600, 58490880⟩ (.fork ⟨12558336, 14060544, 57753600, 58122240⟩ (.leaf ⟨12558336, 13309440, 57753600, 58122240⟩ ⟨(-991861),1808103,0,0,111707694260,103194239121⟩) node30) (.fork ⟨12558336, 14060544, 58122240, 58490880⟩ (.leaf ⟨12558336, 13309440, 58122240, 58490880⟩ ⟨(-995473),1812108,0,0,110147798532,107881608820⟩) (.leaf ⟨13309440, 14060544, 58122240, 58490880⟩ ⟨(-1039215),1898311,0,0,110147798532,107881608820⟩))) (.fork ⟨14060544, 15562752, 57753600, 58490880⟩ (.leaf ⟨14060544, 15562752, 57753600, 58122240⟩ ⟨479592,0,0,0,111707694260,103194239121⟩) (.fork ⟨14060544, 15562752, 58122240, 58490880⟩ node33 (.leaf ⟨14811648, 15562752, 58122240, 58490880⟩ ⟨583817,(-102894),0,0,110147798532,107881608820⟩))))
private theorem check_node36 : checkedTicks node36 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node30) (by decide +kernel)) (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) check_node33 (by decide +kernel))))

private def node39 : Annotated := (.fork ⟨14060544, 14811648, 58490880, 58859520⟩ (.fork ⟨14060544, 14811648, 58490880, 58675200⟩ (.leaf ⟨14060544, 14436096, 58490880, 58675200⟩ ⟨(-1092574),1995185,0,0,109376038223,110279527771⟩) (.leaf ⟨14436096, 14811648, 58490880, 58675200⟩ ⟨0,623319,0,0,109376038223,110279527771⟩)) (.leaf ⟨14060544, 14811648, 58675200, 58859520⟩ ⟨(-1092535),1995115,0,0,108609685321,112713794529⟩))
private theorem check_node39 : checkedTicks node39 = true := (by decide +kernel)

private def node42 : Annotated := (.fork ⟨14811648, 15562752, 58490880, 58859520⟩ (.leaf ⟨14811648, 15562752, 58490880, 58675200⟩ ⟨502737,0,0,0,109376038223,110279527771⟩) (.leaf ⟨14811648, 15562752, 58675200, 58859520⟩ ⟨0,637987,0,0,108609685321,112713794529⟩))
private theorem check_node42 : checkedTicks node42 = true := (by decide +kernel)

private def node45 : Annotated := (.fork ⟨14811648, 15562752, 58859520, 59228160⟩ (.leaf ⟨14811648, 15562752, 58859520, 59043840⟩ ⟨0,637987,0,0,107848701938,115184542131⟩) (.fork ⟨14811648, 15562752, 59043840, 59228160⟩ (.leaf ⟨14811648, 15187200, 59043840, 59228160⟩ ⟨(-1146245),2092625,0,0,107093050453,117691894880⟩) (.leaf ⟨15187200, 15562752, 59043840, 59228160⟩ ⟨0,652745,0,0,107093050453,117691894880⟩)))
private theorem check_node45 : checkedTicks node45 = true := (by decide +kernel)

private def node48 : Annotated := (.fork ⟨12558336, 15562752, 58490880, 59228160⟩ (.fork ⟨12558336, 14060544, 58490880, 59228160⟩ (.leaf ⟨12558336, 14060544, 58490880, 58859520⟩ ⟨(-991784),1807964,0,0,108609685321,112713794529⟩) (.leaf ⟨12558336, 14060544, 58859520, 59228160⟩ ⟨(-995397),1811969,0,0,107093050453,117691894880⟩)) (.fork ⟨14060544, 15562752, 58490880, 59228160⟩ (.fork ⟨14060544, 15562752, 58490880, 58859520⟩ node39 node42) (.fork ⟨14060544, 15562752, 58859520, 59228160⟩ (.leaf ⟨14060544, 14811648, 58859520, 59228160⟩ ⟨(-1092535),1995115,0,0,107093050453,117691894880⟩) node45)))
private theorem check_node48 : checkedTicks node48 = true := (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node39 check_node42) (join (by decide +kernel) (by decide +kernel) check_node45)))

private def node51 : Annotated := (.fork ⟨14811648, 15562752, 59228160, 59596800⟩ (.leaf ⟨14811648, 15562752, 59228160, 59412480⟩ ⟨(-1146206),2092556,0,0,106342693507,120235968267⟩) (.leaf ⟨14811648, 15562752, 59412480, 59596800⟩ ⟨(-1146206),2092556,0,0,105597594004,122816868876⟩))
private theorem check_node51 : checkedTicks node51 = true := (by decide +kernel)

private def node54 : Annotated := (.fork ⟨12558336, 15562752, 59228160, 59965440⟩ (.leaf ⟨12558336, 14060544, 59228160, 59965440⟩ ⟨(-1043578),1866902,0,0,104123020235,128089533167⟩) (.fork ⟨14060544, 15562752, 59228160, 59965440⟩ (.fork ⟨14060544, 15562752, 59228160, 59596800⟩ (.leaf ⟨14060544, 14811648, 59228160, 59596800⟩ ⟨(-1098227),2001156,0,0,105597594004,122816868876⟩) node51) (.leaf ⟨14060544, 15562752, 59596800, 59965440⟩ ⟨(-1092459),1994977,0,0,104123020235,128089533167⟩)))
private theorem check_node54 : checkedTicks node54 = true := (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node51) (by decide +kernel)))

private def node57 : Annotated := (.fork ⟨15562752, 16313856, 59228160, 59596800⟩ (.leaf ⟨15562752, 16313856, 59228160, 59412480⟩ ⟨0,667508,0,0,106342693507,120235968267⟩) (.leaf ⟨15562752, 16313856, 59412480, 59596800⟩ ⟨0,667508,0,0,105597594004,122816868876⟩))
private theorem check_node57 : checkedTicks node57 = true := (by decide +kernel)

private def node60 : Annotated := (.fork ⟨15562752, 16313856, 59596800, 59965440⟩ (.fork ⟨15562752, 16313856, 59596800, 59781120⟩ (.leaf ⟨15562752, 15938304, 59596800, 59781120⟩ ⟨(-1200266),2190701,0,0,104857715106,125434694323⟩) (.leaf ⟨15938304, 16313856, 59596800, 59781120⟩ ⟨0,682361,0,0,104857715106,125434694323⟩)) (.fork ⟨15562752, 16313856, 59781120, 59965440⟩ (.leaf ⟨15562752, 15938304, 59781120, 59965440⟩ ⟨(-1200266),2190701,0,0,104123020235,128089533167⟩) (.leaf ⟨15938304, 16313856, 59781120, 59965440⟩ ⟨(-1227408),2239977,0,0,104123020235,128089533167⟩)))
private theorem check_node60 : checkedTicks node60 = true := (by decide +kernel)

private def node63 : Annotated := (.fork ⟨15562752, 18567168, 59228160, 59965440⟩ (.fork ⟨15562752, 17064960, 59228160, 59965440⟩ (.fork ⟨15562752, 17064960, 59228160, 59596800⟩ node57 (.leaf ⟨16313856, 17064960, 59228160, 59596800⟩ ⟨638031,(-112459),0,0,105597594004,122816868876⟩)) (.fork ⟨15562752, 17064960, 59596800, 59965440⟩ node60 (.leaf ⟨16313856, 17064960, 59596800, 59965440⟩ ⟨549413,0,0,0,104123020235,128089533167⟩))) (.leaf ⟨17064960, 18567168, 59228160, 59965440⟩ ⟨1469946,(-337765),0,0,104123020235,128089533167⟩))
private theorem check_node63 : checkedTicks node63 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node57 (by decide +kernel)) (join (by decide +kernel) check_node60 (by decide +kernel))) (by decide +kernel))

private def node66 : Annotated := (.fork ⟨12558336, 18567168, 57016320, 59965440⟩ (.fork ⟨12558336, 18567168, 57016320, 58490880⟩ (.fork ⟨12558336, 15562752, 57016320, 58490880⟩ node27 node36) (.leaf ⟨15562752, 18567168, 57016320, 58490880⟩ ⟨610722,(-107641),0,0,110147798532,107881608820⟩)) (.fork ⟨12558336, 18567168, 58490880, 59965440⟩ (.fork ⟨12558336, 15562752, 58490880, 59965440⟩ node48 node54) (.fork ⟨15562752, 18567168, 58490880, 59965440⟩ (.leaf ⟨15562752, 18567168, 58490880, 59228160⟩ ⟨525901,0,0,0,107093050453,117691894880⟩) node63)))
private theorem check_node66 : checkedTicks node66 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node27 check_node36) (by decide +kernel)) (join (by decide +kernel) (join (by decide +kernel) check_node48 check_node54) (join (by decide +kernel) (by decide +kernel) check_node63)))

private def node69 : Annotated := (.fork ⟨12558336, 15562752, 59965440, 60702720⟩ (.leaf ⟨12558336, 14060544, 59965440, 60702720⟩ ⟨(-7864460370),10000000000,0,0,101235358382,139080473610⟩) (.leaf ⟨14060544, 15562752, 59965440, 60702720⟩ ⟨(-1098150),2001017,0,0,101235358382,139080473610⟩))
private theorem check_node69 : checkedTicks node69 = true := (by decide +kernel)

private def node72 : Annotated := (.fork ⟨16313856, 17064960, 59965440, 60334080⟩ (.leaf ⟨16313856, 17064960, 59965440, 60149760⟩ ⟨0,1058612,0,0,103393473069,130781464857⟩) (.leaf ⟨16313856, 17064960, 60149760, 60334080⟩ ⟨0,1058612,0,0,102669037540,133510559670⟩))
private theorem check_node72 : checkedTicks node72 = true := (by decide +kernel)

private def node75 : Annotated := (.fork ⟨16313856, 17064960, 60334080, 60702720⟩ (.leaf ⟨16313856, 17064960, 60334080, 60518400⟩ ⟨0,1058612,0,0,101949677832,136276878662⟩) (.leaf ⟨16313856, 17064960, 60518400, 60702720⟩ ⟨(-1254600),2289343,0,0,101235358382,139080473610⟩))
private theorem check_node75 : checkedTicks node75 = true := (by decide +kernel)

private def node78 : Annotated := (.fork ⟨15562752, 18567168, 59965440, 60702720⟩ (.fork ⟨15562752, 17064960, 59965440, 60702720⟩ (.fork ⟨15562752, 17064960, 59965440, 60334080⟩ (.leaf ⟨15562752, 16313856, 59965440, 60334080⟩ ⟨(-1200228),2190631,0,0,102669037540,133510559670⟩) node72) (.fork ⟨15562752, 17064960, 60334080, 60702720⟩ (.leaf ⟨15562752, 16313856, 60334080, 60702720⟩ ⟨(-1200228),2190631,0,0,101235358382,139080473610⟩) node75)) (.leaf ⟨17064960, 18567168, 59965440, 60702720⟩ ⟨1125630,0,0,0,101235358382,139080473610⟩))
private theorem check_node78 : checkedTicks node78 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node72) (join (by decide +kernel) (by decide +kernel) check_node75)) (by decide +kernel))

private def node81 : Annotated := (.fork ⟨15562752, 18567168, 60702720, 61440000⟩ (.fork ⟨15562752, 17064960, 60702720, 61440000⟩ (.leaf ⟨15562752, 17064960, 60702720, 61071360⟩ ⟨(-1200151),2190493,0,0,99821699242,144799651909⟩) (.leaf ⟨15562752, 17064960, 61071360, 61440000⟩ ⟨(-1205918),2196613,0,0,98427780557,150668321993⟩)) (.fork ⟨17064960, 18567168, 60702720, 61440000⟩ (.leaf ⟨17064960, 18567168, 60702720, 61071360⟩ ⟨0,1104215,0,0,99821699242,144799651909⟩) (.leaf ⟨17064960, 18567168, 61071360, 61440000⟩ ⟨0,1104215,0,0,98427780557,150668321993⟩)))
private theorem check_node81 : checkedTicks node81 = true := (by decide +kernel)

private def node84 : Annotated := (.fork ⟨15562752, 18567168, 61440000, 62177280⟩ (.leaf ⟨15562752, 17064960, 61440000, 62177280⟩ ⟨(-1209637),2200736,0,0,95698065779,162854295063⟩) (.fork ⟨17064960, 18567168, 61440000, 62177280⟩ (.leaf ⟨17064960, 18567168, 61440000, 61808640⟩ ⟨0,1104215,0,0,97053326673,156686560938⟩) (.leaf ⟨17064960, 18567168, 61808640, 62177280⟩ ⟨0,1104215,0,0,95698065779,162854295063⟩)))
private theorem check_node84 : checkedTicks node84 = true := (by decide +kernel)

private def node87 : Annotated := (.fork ⟨15562752, 18567168, 62177280, 62914560⟩ (.leaf ⟨15562752, 17064960, 62177280, 62914560⟩ ⟨(-1266522),2265592,0,0,93044054655,175637200108⟩) (.fork ⟨17064960, 18567168, 62177280, 62914560⟩ (.leaf ⟨17064960, 18567168, 62177280, 62545920⟩ ⟨(-1309246),2388552,0,0,94361729863,169171299821⟩) (.leaf ⟨17064960, 18567168, 62545920, 62914560⟩ ⟨(-1315089),2394753,0,0,93044054655,175637200108⟩)))
private theorem check_node87 : checkedTicks node87 = true := (by decide +kernel)

private def node90 : Annotated := (.fork ⟨12558336, 18567168, 59965440, 62914560⟩ (.fork ⟨12558336, 18567168, 59965440, 61440000⟩ (.fork ⟨12558336, 15562752, 59965440, 61440000⟩ node69 (.leaf ⟨12558336, 15562752, 60702720, 61440000⟩ ⟨(-1043419),1866617,0,0,98427780557,150668321993⟩)) (.fork ⟨15562752, 18567168, 59965440, 61440000⟩ node78 node81)) (.fork ⟨12558336, 18567168, 61440000, 62914560⟩ (.leaf ⟨12558336, 15562752, 61440000, 62914560⟩ ⟨(-7864460435),10000000000,0,0,93044054655,175637200108⟩) (.fork ⟨15562752, 18567168, 61440000, 62914560⟩ node84 node87)))
private theorem check_node90 : checkedTicks node90 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node69 (by decide +kernel)) (join (by decide +kernel) check_node78 check_node81)) (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) check_node84 check_node87)))

private def node93 : Annotated := (.fork ⟨540672, 24576000, 57016320, 62914560⟩ (.fork ⟨540672, 12558336, 57016320, 62914560⟩ (.fork ⟨540672, 12558336, 57016320, 59965440⟩ (.leaf ⟨540672, 6549504, 57016320, 59965440⟩ ⟨(-7864799354),10000000000,0,0,104123020235,128089533167⟩) node15) (.leaf ⟨540672, 12558336, 59965440, 62914560⟩ ⟨(-7864799613),10000000000,0,0,93044054655,175637200108⟩)) (.fork ⟨12558336, 24576000, 57016320, 62914560⟩ (.fork ⟨12558336, 24576000, 57016320, 59965440⟩ node66 (.leaf ⟨18567168, 24576000, 57016320, 59965440⟩ ⟨1592240,(-365907),0,0,104123020235,128089533167⟩)) (.fork ⟨12558336, 24576000, 59965440, 62914560⟩ node90 (.leaf ⟨18567168, 24576000, 59965440, 62914560⟩ ⟨1219237,0,0,0,93044054655,175637200108⟩))))
private theorem check_node93 : checkedTicks node93 = true := (join (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node15) (by decide +kernel)) (join (by decide +kernel) (join (by decide +kernel) check_node66 (by decide +kernel)) (join (by decide +kernel) check_node90 (by decide +kernel))))

private def node96 : Annotated := (.fork ⟨12558336, 18567168, 62914560, 65863680⟩ (.fork ⟨12558336, 18567168, 62914560, 64389120⟩ (.leaf ⟨12558336, 15562752, 62914560, 64389120⟩ ⟨(-7864460435),10000000000,0,0,87954803588,202977031291⟩) (.fork ⟨15562752, 18567168, 62914560, 64389120⟩ (.leaf ⟨15562752, 18567168, 62914560, 63651840⟩ ⟨(-1266363),2265308,0,0,90463647684,189013438325⟩) (.leaf ⟨15562752, 18567168, 63651840, 64389120⟩ ⟨(-7864369813),10000000000,0,0,87954803588,202977031291⟩))) (.leaf ⟨12558336, 18567168, 64389120, 65863680⟩ ⟨(-7864460564),10000000000,0,0,83143920404,232630779337⟩))
private theorem check_node96 : checkedTicks node96 = true := (by decide +kernel)

private def node99 : Annotated := (.fork ⟨18567168, 24576000, 62914560, 65863680⟩ (.fork ⟨18567168, 24576000, 62914560, 64389120⟩ (.fork ⟨18567168, 21571584, 62914560, 64389120⟩ (.leaf ⟨18567168, 21571584, 62914560, 63651840⟩ ⟨0,1196295,0,0,90463647684,189013438325⟩) (.leaf ⟨18567168, 21571584, 63651840, 64389120⟩ ⟨0,1196295,0,0,87954803588,202977031291⟩)) (.leaf ⟨21571584, 24576000, 62914560, 64389120⟩ ⟨1842853,(-423578),0,0,87954803588,202977031291⟩)) (.fork ⟨18567168, 24576000, 64389120, 65863680⟩ (.fork ⟨18567168, 21571584, 64389120, 65863680⟩ (.leaf ⟨18567168, 21571584, 64389120, 65126400⟩ ⟨0,1196295,0,0,85515537703,217519669173⟩) (.leaf ⟨18567168, 21571584, 65126400, 65863680⟩ ⟨(-1419590),2588877,0,0,83143920404,232630779337⟩)) (.leaf ⟨21571584, 24576000, 64389120, 65863680⟩ ⟨1411060,0,0,0,83143920404,232630779337⟩)))
private theorem check_node99 : checkedTicks node99 = true := (by decide +kernel)

private def node102 : Annotated := (.fork ⟨18567168, 24576000, 65863680, 68812800⟩ (.fork ⟨18567168, 24576000, 65863680, 67338240⟩ (.leaf ⟨18567168, 21571584, 65863680, 67338240⟩ ⟨(-7864276822),10000000000,0,0,78596179151,264505351922⟩) (.leaf ⟨21571584, 24576000, 65863680, 67338240⟩ ⟨0,1384215,0,0,78596179151,264505351922⟩)) (.fork ⟨18567168, 24576000, 67338240, 68812800⟩ (.leaf ⟨18567168, 21571584, 67338240, 68812800⟩ ⟨(-7864276822),10000000000,0,0,74297186701,298474628289⟩) (.leaf ⟨21571584, 24576000, 67338240, 68812800⟩ ⟨0,1384215,0,0,74297186701,298474628289⟩)))
private theorem check_node102 : checkedTicks node102 = true := (by decide +kernel)

private def node105 : Annotated := (.fork ⟨540672, 24576000, 62914560, 68812800⟩ (.leaf ⟨540672, 12558336, 62914560, 68812800⟩ ⟨(-7864799613),10000000000,0,0,74297186701,298474628289⟩) (.fork ⟨12558336, 24576000, 62914560, 68812800⟩ (.fork ⟨12558336, 24576000, 62914560, 65863680⟩ node96 node99) (.fork ⟨12558336, 24576000, 65863680, 68812800⟩ (.leaf ⟨12558336, 18567168, 65863680, 68812800⟩ ⟨(-7864460564),10000000000,0,0,74297186701,298474628289⟩) node102)))
private theorem check_node105 : checkedTicks node105 = true := (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) check_node96 check_node99) (join (by decide +kernel) (by decide +kernel) check_node102)))

private def node108 : Annotated := (.fork ⟨540672, 24576000, 21626880, 68812800⟩ (.leaf ⟨540672, 24576000, 21626880, 45219840⟩ ⟨0,0,0,0,182741591561,14272844390⟩) (.fork ⟨540672, 24576000, 45219840, 68812800⟩ (.fork ⟨540672, 24576000, 45219840, 57016320⟩ (.leaf ⟨540672, 24576000, 45219840, 51118080⟩ ⟨0,0,0,0,145922124703,39305431345⟩) node9) (.fork ⟨540672, 24576000, 57016320, 68812800⟩ node93 node105)))
private theorem check_node108 : checkedTicks node108 = true := (join (by decide +kernel) (by decide +kernel) (join (by decide +kernel) (join (by decide +kernel) (by decide +kernel) check_node9) (join (by decide +kernel) check_node93 check_node105)))

def certificate : Tree := node108.erase
theorem certified : checked initial certificate = true := by
  have h : unpackLow node108.box = initial := by decide +kernel
  exact h ▸ checkedSound node108 check_node108
theorem leafCount : Cap77WidthChart.leafCount certificate = 107 := by decide +kernel

end TriangleFreeTransition.Cap77LowZeroChart
