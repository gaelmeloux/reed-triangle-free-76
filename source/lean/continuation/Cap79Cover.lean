import Cap79FastMass

namespace TriangleFreeTransition.Cap79Scalar
open Finset

private structure Box where
  rl : ℚ
  rh : ℚ
  ul : ℚ
  uh : ℚ

private def Inside (b : Box) (r u : ℝ) : Prop :=
  (b.rl:ℝ) ≤ r ∧ r ≤ (b.rh:ℝ) ∧ (b.ul:ℝ) ≤ u ∧ u ≤ (b.uh:ℝ)

private def trim (lo hi : ℕ) (b : Box) : Box :=
  {b with ul := (lower.map fun (a,c) => a*b.rl+c*hi).foldr max b.ul,
          uh := min b.uh ((segment 41 2).1*b.rh+(segment 41 2).2*lo)}

private theorem fold_le (xs : List ℚ) (y : ℝ) (s : ℚ) (hs : (s:ℝ) ≤ y)
    (hx : ∀ a ∈ xs, (a:ℝ) ≤ y) : ((xs.foldr max s:ℚ):ℝ) ≤ y := by
  induction xs with
  | nil => exact hs
  | cons a xs ih =>
    simp only [List.foldr_cons,Rat.cast_max]
    exact max_le (hx _ (by simp)) (ih (fun v hv => hx _ (by simp [hv])))

private theorem trim_sound {m N : ℕ} {r u p t z : ℝ} (pro : Profile m N r u p t z)
    {lo hi : ℕ} (ll : lo≤N) (hh : N≤hi)
    {b : Box} (bs : Inside b r u) : Inside (trim lo hi b) r u := by
  obtain ⟨rl,rh,ul,uh⟩ := bs
  refine ⟨rl,rh,?_,?_⟩
  · apply fold_le _ _ _ ul
    intro j hj
    obtain ⟨⟨a,c⟩,hc,rfl⟩ := List.mem_map.mp hj
    have pos : 0 ≤ a := by
      have values : lower.all (fun el => decide (0 ≤ el.1)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp values _ hc)
    have c0 : c ≤ 0 := by
      have vals : lower.all (fun el => decide (el.2 ≤ 0)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp vals _ hc)
    push_cast
    exact (add_le_add (mul_le_mul_of_nonneg_left rl (by exact_mod_cast pos : 0 ≤ (a:ℝ)))
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hh : (N:ℝ)≤hi)
        (by exact_mod_cast c0 : (c:ℝ)≤0))).trans (pro.bot _ hc)
  · change u ≤ ((min _ _:ℚ):ℝ)
    push_cast
    apply le_min uh
    have hc : (0:ℝ) ≤ ((segment 41 2).1:ℝ) := by
      exact_mod_cast (show (0:ℚ) ≤ (segment 41 2).1 by decide +kernel)
    have ec : ((segment 41 2).2:ℝ) ≤ 0 := by
      exact_mod_cast (show (segment 41 2).2 ≤ 0 by decide +kernel)
    exact pro.top.trans (add_le_add (mul_le_mul_of_nonneg_left rh hc)
      (mul_le_mul_of_nonpos_left (by exact_mod_cast ll : (lo:ℝ) ≤ N) ec))

private def pairFloor (m : ℕ) (b : Box) := max 0 (
  max 0 (m+b.rl)*max 0 (m+b.ul)-m-b.uh/2)
private def tripleFloor (m : ℕ) (b : Box) := max 0 (
  max 0 (m+b.ul)*max 0 ((max 0 (m+b.rl))^2-m-b.rh/2)-
    2*(m+b.rh)*(m+b.uh/2)+2*m)
private def payment (m : ℕ) (b : Box) :=
  0.0709+0.001102*pairFloor m b+0.0000325*tripleFloor m b

private theorem pay_le {m N : ℕ} {r u p t z : ℝ} (pro : Profile m N r u p t z)
    {b : Box} (bs : Inside b r u) : (payment m b:ℝ) ≤ 0.0709+0.001102*p+0.0000325*t := by
  obtain ⟨rl,rh,ul,uh⟩ := bs
  have r0 : 0 ≤ r := (by positivity : 0 ≤ (N:ℝ)/41).trans pro.rlo
  have ru0 : 0 ≤ u := pro.ulo
  have mh : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have lR : max 0 ((m:ℝ)+b.rl) ≤ m+r :=
    max_le (by linarith) (by linarith only [rl])
  have lU : max 0 ((m:ℝ)+b.ul) ≤ m+u :=
    max_le (by linarith) (by linarith only [ul])
  have pLo : (pairFloor m b : ℝ) ≤ p := by
    unfold pairFloor
    push_cast
    apply le_trans (max_le_max_left 0 _) pro.pair
    linarith only [mul_le_mul lR lU (le_max_left _ _) (by linarith : 0 ≤ (m:ℝ)+r),uh]
  have tLo : (tripleFloor m b : ℝ) ≤ t := by
    unfold tripleFloor
    push_cast
    apply le_trans (max_le_max_left 0 _) pro.triple
    have sq := pow_le_pow_left₀ (le_max_left _ _) lR 2
    have inn := max_le_max_left 0 (show (max 0 ((m:ℝ)+b.rl))^2-m-(b.rh:ℝ)/2
      ≤ (m+r)^2-m-r/2 by linarith only [sq,rh])
    have keep := mul_le_mul lU inn (le_max_left _ _) (by linarith : 0 ≤ (m:ℝ)+u)
    have diag := mul_le_mul (show (m:ℝ)+r ≤ m+(b.rh:ℝ) by linarith only [rh])
      (show (m:ℝ)+u/2 ≤ m+(b.uh:ℝ)/2 by linarith only [uh])
      (by linarith : 0 ≤ (m:ℝ)+u/2) (by linarith : 0 ≤ (m:ℝ)+(b.rh:ℝ))
    linarith only [keep,diag]
  unfold payment
  push_cast
  linarith only [pLo,tLo]

private def charge (n N h : ℕ) (b : Box) : ℚ :=
  let rr := max 0 (b.rh-h/41)
  max 0 (min ((N-h:ℕ)+0.551314*rr+1.652736*b.uh)
    (n*(1+1/(2*((n:ℚ)-1)))*rr))

private def rounded (n N h : ℕ) (b : Box) : ℚ :=
  (⌈256*charge n N h b⌉:ℚ)/256

private def eval (n N h v : ℕ) (b : Box) : ℚ :=
  Cap79FastMass.fast n h v (rounded n N h b)

private def wide (N : ℕ) (b : Box) : ℕ :=
  max 2 (min 41 ⌈((N:ℚ)-3)/(b.rh-3/41)⌉₊)

private def accepted (m lo hi : ℕ) (b : Box) : Bool :=
  let n := 41-m
  let v := wide lo b
  decide (b.uh < b.ul ∨ 1 ≤ payment m b ∨ eval n hi 0 2 b ≤ payment m b ∨
    (4≤lo ∧ (v=2 ∨ ((v:ℚ)-1)*(b.rh-3/41)<lo-3) ∧ eval n hi 4 v b ≤ payment m b))

private theorem eval_sound {m N : ℕ} (hm : m < 24) {r u p t z : ℝ} (pro : Profile m N r u p t z)
    {hi : ℕ} (Nhi : N ≤ hi)
    {b : Box} (bs : Inside b r u) (h v : ℕ) (v0 : 2 ≤ v) (v1 : v ≤ 41)
    (good : h=0 ∨ (h=4 ∧ 4≤N ∧ (v=2 ∨ ((v:ℝ)-1)*(r-3/41)<N-3))) :
    z ≤ (eval (41-m) hi h v b:ℝ) := by
  let n := 41-m
  have np : 2 ≤ n := by dsimp [n]; omega
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have n1 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hh : h ≤ N := by rcases good with e|⟨e,hi,_⟩ <;> omega
  have rr : r-(h:ℝ)/41 ≤ max 0 ((b.rh:ℝ)-(h:ℝ)/41) :=
    (sub_le_sub_right bs.2.1 _).trans (le_max_right _ _)
  have lb : loss n N h r u ≤ (charge n hi h b:ℝ) := by
    unfold loss charge
    push_cast [Nat.cast_sub (hh.trans Nhi)]
    apply le_trans _ (le_max_right _ _)
    apply min_le_min
    · linarith only [rr,bs.2.2.2,(by exact_mod_cast Nhi : (N:ℝ)≤hi)]
    · exact mul_le_mul_of_nonneg_left rr (by positivity)
  have ch0 : 0 ≤ charge n hi h b := le_max_left _ _
  have ceil := Int.le_ceil (256*charge n hi h b)
  have floor : charge n hi h b ≤ rounded n hi h b := by
    unfold rounded
    linarith only [ceil]
  have non := ch0.trans floor
  obtain ⟨a0,a1,ac⟩ := Cap79Probability.prob_spec (rounded n hi h b) n non (by omega)
  unfold eval
  rw [Cap79FastMass.fast_eq]
  apply pro.bin h v good v0 v1 _ a0 a1
  apply ac.trans (Real.exp_le_exp.mpr _)
  apply div_le_div_of_nonneg_right _ nr.le
  exact neg_le_neg (lb.trans (by exact_mod_cast floor))

private theorem leaf {m N : ℕ} (hm : m < 24) {r u p t z : ℝ} (pro : Profile m N r u p t z)
    {lo hi : ℕ} (ll : lo≤N) (hh : N≤hi)
    (b : Box) (bs : Inside b r u) (ok : accepted m lo hi b = true) :
    z ≤ 0.0709+0.001102*p+0.0000325*t := by
  change decide _ = true at ok
  obtain e | e | e | ⟨cap,wideOK,e⟩ := of_decide_eq_true ok
  · have bad : (b.uh:ℝ)<b.ul := by exact_mod_cast e
    exact (not_lt_of_ge (bs.2.2.1.trans bs.2.2.2) bad).elim
  · exact pro.one.trans ((show (1:ℝ) ≤ payment m b by exact_mod_cast e).trans (pay_le pro bs))
  · exact (eval_sound hm pro hh bs 0 2 (by decide) (by decide) (Or.inl rfl)).trans
      ((show (eval (41-m) hi 0 2 b:ℝ) ≤ payment m b by exact_mod_cast e).trans (pay_le pro bs))
  · let v := wide lo b
    have v0 : 2 ≤ v := le_max_left _ _
    have v1 : v ≤ 41 := max_le (by decide) (min_le_left _ _)
    have valid : v=2 ∨ ((v:ℝ)-1)*(r-3/41) < N-3 := by
      rcases wideOK with ok | ok
      · exact Or.inl ok
      · right
        have oo := (Rat.cast_lt (K:=ℝ)).mpr ok
        push_cast at oo
        exact (mul_le_mul_of_nonneg_left (sub_le_sub_right bs.2.1 _)
          (sub_nonneg.mpr (by exact_mod_cast (show 1≤v by omega)) : 0 ≤ (v:ℝ)-1)).trans_lt (oo.trans_le (sub_le_sub_right (by exact_mod_cast ll : (lo:ℝ) ≤ N) (3:ℝ)))
    exact (eval_sound hm pro hh bs 4 v v0 v1 (Or.inr ⟨rfl,cap.trans ll,valid⟩)).trans
      ((show (eval (41-m) hi 4 v b:ℝ) ≤ payment m b by exact_mod_cast e).trans (pay_le pro bs))

private def part (b : Box) (right : Bool) : Box :=
  if 3*(b.uh-b.ul)>b.rh-b.rl then
    if right then {b with ul := (b.ul+b.uh)/2} else {b with uh := (b.ul+b.uh)/2}
  else if right then {b with rl := (b.rl+b.rh)/2} else {b with rh := (b.rl+b.rh)/2}

private def verify (m lo hi : ℕ) : ℕ → Box → Bool
  | 0,b => accepted m lo hi (trim lo hi b)
  | k+1,b => let b' := trim lo hi b
             accepted m lo hi b' || (verify m lo hi k (part b' false) && verify m lo hi k (part b' true))

private theorem verify_sound {m N : ℕ} (hm : m<24) {r u p t z : ℝ} (pro : Profile m N r u p t z)
    {lo hi : ℕ} (ll : lo≤N) (hh : N≤hi)
    (k : ℕ) (b : Box) (bs : Inside b r u) (ok : verify m lo hi k b = true) :
    z ≤ 0.0709+0.001102*p+0.0000325*t := by
  induction k generalizing b with
  | zero => exact leaf hm pro ll hh _ (trim_sound pro ll hh bs) ok
  | succ k ih =>
    let bb := trim lo hi b
    have cur : Inside bb r u := trim_sound pro ll hh bs
    simp only [verify,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok | ⟨lft,rgt⟩
    · exact leaf hm pro ll hh _ cur ok
    · obtain ⟨rl,rh,ul,uh⟩ := cur
      by_cases dir : 3*(bb.uh-bb.ul)>bb.rh-bb.rl
      · by_cases mid : u ≤ ((bb.ul:ℝ)+bb.uh)/2
        · apply ih (part bb false) _ lft
          simpa [Inside,part,dir] using And.intro rl (And.intro rh (And.intro ul mid))
        · apply ih (part bb true) _ rgt
          simpa [Inside,part,dir] using And.intro rl (And.intro rh (And.intro (le_of_not_ge mid) uh))
      · by_cases mid : r ≤ ((bb.rl:ℝ)+bb.rh)/2
        · apply ih (part bb false) _ lft
          simpa [Inside,part,dir] using And.intro rl (And.intro mid (And.intro ul uh))
        · apply ih (part bb true) _ rgt
          simpa [Inside,part,dir] using And.intro (le_of_not_ge mid) (And.intro rh (And.intro ul uh))

private def initial (lo hi : ℕ) : Box := ⟨lo/41,hi/2,0,(hi:ℚ)/2*0.133884⟩

private def checkGroups (m low : ℕ) : List ℕ → Bool
  | [] => decide (78-m < low)
  | high :: tail => verify m low high 16 (initial low high) && checkGroups m (high+1) tail

/-- Endpoints of consecutive degree intervals for a given singleton count. -/
private def groups : ℕ → List ℕ
  | 0 => [39,78]
  | 1 => [38,77]
  | 2 => [76]
  | 3 => [75]
  | 4 => [74]
  | 5 => [36,73]
  | 6 => [36,72]
  | 7 => [35,71]
  | 8 => [35,70]
  | 9 => [34,69]
  | 10 => [34,68]
  | 11 => [33,50,67]
  | 12 => [33,50,58,66]
  | 13 => [32,49,57,65]
  | 14 => [32,48,56,60,62,64]
  | 15 => [31,47,55,59,61,62,63]
  | 16 => [31,47,55,59,61,62]
  | 17 => [30,46,54,58,61]
  | 18 => [30,45,53,57,60]
  | 19 => [29,44,52,56,59]
  | 20 => [29,44,51,58]
  | 21 => [28,43,57]
  | 22 => [56]
  | 23 => [55]
  | _ => []

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem chart0 : checkGroups 0 0 (groups 0) = true := by decide +kernel
private theorem chart1 : checkGroups 1 0 (groups 1) = true := by decide +kernel
private theorem chart2 : checkGroups 2 0 (groups 2) = true := by decide +kernel
private theorem chart3 : checkGroups 3 0 (groups 3) = true := by decide +kernel
private theorem chart4 : checkGroups 4 0 (groups 4) = true := by decide +kernel
private theorem chart5 : checkGroups 5 0 (groups 5) = true := by decide +kernel
private theorem chart6 : checkGroups 6 0 (groups 6) = true := by decide +kernel
private theorem chart7 : checkGroups 7 0 (groups 7) = true := by decide +kernel
private theorem chart8 : checkGroups 8 0 (groups 8) = true := by decide +kernel
private theorem chart9 : checkGroups 9 0 (groups 9) = true := by decide +kernel
private theorem chart10 : checkGroups 10 0 (groups 10) = true := by decide +kernel
private theorem chart11 : checkGroups 11 0 (groups 11) = true := by decide +kernel
private theorem chart12 : checkGroups 12 0 (groups 12) = true := by decide +kernel
private theorem chart13 : checkGroups 13 0 (groups 13) = true := by decide +kernel
private theorem chart14 : checkGroups 14 0 (groups 14) = true := by decide +kernel
private theorem chart15 : checkGroups 15 0 (groups 15) = true := by decide +kernel
private theorem chart16 : checkGroups 16 0 (groups 16) = true := by decide +kernel
private theorem chart17 : checkGroups 17 0 (groups 17) = true := by decide +kernel
private theorem chart18 : checkGroups 18 0 (groups 18) = true := by decide +kernel
private theorem chart19 : checkGroups 19 0 (groups 19) = true := by decide +kernel
private theorem chart20 : checkGroups 20 0 (groups 20) = true := by decide +kernel
private theorem chart21 : checkGroups 21 0 (groups 21) = true := by decide +kernel
private theorem chart22 : checkGroups 22 0 (groups 22) = true := by decide +kernel
private theorem chart23 : checkGroups 23 0 (groups 23) = true := by decide +kernel

private theorem chart (m : ℕ) (hm : m<24) : checkGroups m 0 (groups m) = true := by
  interval_cases m
  · exact chart0
  · exact chart1
  · exact chart2
  · exact chart3
  · exact chart4
  · exact chart5
  · exact chart6
  · exact chart7
  · exact chart8
  · exact chart9
  · exact chart10
  · exact chart11
  · exact chart12
  · exact chart13
  · exact chart14
  · exact chart15
  · exact chart16
  · exact chart17
  · exact chart18
  · exact chart19
  · exact chart20
  · exact chart21
  · exact chart22
  · exact chart23

theorem cap79Scalar (m N : ℕ) (hm : m<24) (degree : m+N≤78)
    (r u p t z : ℝ) (pro : Profile m N r u p t z) :
    z ≤ 0.0709+0.001102*p+0.0000325*t := by
  suffices every : ∀ (ls : List ℕ) (lo : ℕ), lo≤N → checkGroups m lo ls = true → _ by
    exact every (groups m) 0 (Nat.zero_le _) (chart m hm)
  intro ls
  induction ls with
  | nil =>
    intro lo ll doneG
    have hh : 78-m < lo := of_decide_eq_true doneG
    omega
  | cons hi tl ih =>
    intro lo ll ok
    simp only [checkGroups,Bool.and_eq_true] at ok
    by_cases hh : N ≤ hi
    · apply verify_sound hm pro ll hh 16 (initial lo hi) _ ok.1
      have lreal : (lo:ℝ) ≤ N := by exact_mod_cast ll
      have hreal : (N:ℝ) ≤ hi := by exact_mod_cast hh
      simp only [Inside, initial, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
        Rat.cast_mul, Rat.cast_ofScientific]
      refine ⟨?_,?_,pro.ulo,?_⟩
      · linarith only [lreal,pro.rlo]
      · linarith only [hreal,pro.rhi]
      · linarith only [hreal,pro.uhi]
    · exact ih (hi+1) (by omega) ok.2

end TriangleFreeTransition.Cap79Scalar
