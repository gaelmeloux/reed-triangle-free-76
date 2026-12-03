import Cap81TripleStar
import UpperGraphFit

namespace TriangleFreeTransition.Cap79Profile

open Finset UpperCount PairStar TripleStar

variable {I : Type*} [DecidableEq I]

/-- For a prescribed threshold the reciprocal total certifies four wide rows.
The strict inequality handles equality at an integer threshold. -/
theorem fourWide (W : Finset I) (s : I → ℕ) (v : ℕ)
    (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) (hv : 2 ≤ v) (vq : v ≤ 41)
    (enough : 4 ≤ W.card)
    (room : v = 2 ∨ ((v:ℝ)-1)*((∑ i ∈ W, 1/(s i:ℝ))-3/41) < W.card-3) :
    ∃ D ⊆ W, D.card = 4 ∧ ∀ i ∈ D, v ≤ s i := by
  rcases room with rfl | room
  · obtain ⟨D,sub,h4⟩ := exists_subset_card_eq enough
    exact ⟨D,sub,h4,fun i hi => (hs i (sub hi)).1⟩
  let B := W.filter fun i => v ≤ s i
  have sub : B ⊆ W := filter_subset _ _
  by_cases many : 4 ≤ B.card
  · obtain ⟨D,hD,h4⟩ := exists_subset_card_eq many
    exact ⟨D,hD.trans sub,h4,fun i hi => (mem_filter.mp (hD hi)).2⟩
  · have cb : B.card ≤ 3 := by omega
    have b3 : (B.card:ℝ) ≤ 3 := by exact_mod_cast cb
    have v1 : (0:ℝ) ≤ (v:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ v by omega))
    have vTop : (v:ℝ) ≤ 41 := by exact_mod_cast vq
    have v41 : (v:ℝ)-1 ≤ 41 := by linarith
    have big (i) (hi : i ∈ B) : ((v:ℝ)-1) / 41 ≤ ((v:ℝ)-1) * (1/(s i:ℝ)) := by
      have hsi := hs i (sub hi)
      have bound : 1/(41:ℝ) ≤ 1/(s i:ℝ) := by
        apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < s i by omega))
        exact_mod_cast hsi.2
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left bound v1
    have small (i) (hi : i ∈ W \ B) : (1:ℝ) ≤ ((v:ℝ)-1) * (1/(s i:ℝ)) := by
      obtain ⟨iw,ib⟩ := mem_sdiff.mp hi
      have hsi := hs i iw
      have lv : s i < v := by by_contra! h; exact ib (mem_filter.mpr ⟨iw,h⟩)
      have le : (s i:ℝ) + 1 ≤ v := by exact_mod_cast lv
      rw [mul_one_div]
      exact (one_le_div (by exact_mod_cast (show 0 < s i by omega) : (0:ℝ) < s i)).mpr (by linarith)
    have largeSum := sum_le_sum big
    have smallSum := sum_le_sum small
    simp only [sum_const,nsmul_eq_mul,←mul_sum,mul_one] at largeSum smallSum
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at smallSum
    have total := sum_sdiff (f:=fun i => 1/(s i:ℝ)) sub
    have rtotal := congrArg (fun z : ℝ => ((v:ℝ)-1)*z) total
    nlinarith only [room,largeSum,smallSum,rtotal,mul_nonneg (sub_nonneg.mpr b3) (sub_nonneg.mpr v41)]

/-- The deleted reciprocal mass is at least one full-list reciprocal per row. -/
theorem prefixReciprocal (W D : Finset I) (sub : D ⊆ W) (s : I → ℕ)
    (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) :
    (∑ i ∈ W \ D, 1/(s i:ℝ)) ≤ (∑ i ∈ W, 1/(s i:ℝ)) - D.card/41 := by
  have per (i) (hi : i ∈ D) : (1:ℝ)/41 ≤ 1/(s i:ℝ) := by
    have hsi := hs i (sub hi)
    apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < s i by omega))
    exact_mod_cast hsi.2
  have bound := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at bound
  linarith only [bound,sum_sdiff (f:=fun i => 1/(s i:ℝ)) sub]

noncomputable def rowCost (n s : ℕ) : ℝ :=
  ((min s n : ℕ):ℝ) * Real.log ((s:ℝ)/((s:ℝ)-1))

private theorem logCharge (s : ℕ) (hs : 2 ≤ s) :
    Real.log ((s:ℝ)/((s:ℝ)-1)) ≤ (1+charge growthTime s/s)/s := by
  have h0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h1 : (1:ℝ) < s := by exact_mod_cast hs
  have bound := chargeSurvival growthTime s hs
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (div_pos (sub_pos.mpr h1) h0),inv_div] at bound
  exact (Real.log_le_iff_le_exp (div_pos h0 (sub_pos.mpr h1))).mpr bound

private theorem chargeSecond (s : ℕ) (hs : 2 ≤ s) :
    charge growthTime s ≤ (s:ℝ)/(2*((s:ℝ)-1)) := by
  by_cases small : s < 8
  · interval_cases s <;> norm_num [charge]
  · have h8 : (8:ℝ) ≤ s := by exact_mod_cast (show 8 ≤ s by omega)
    simp only [charge,ite_eq_right small,listRemainder,ite_eq_right (show s ≠ 1 by omega)]
    change 1/2 + 1/(3*(s:ℝ)) + 1/(4*(s:ℝ)*((s:ℝ)-1)) ≤ _
    obtain ⟨z,hz,e⟩ := le_iff_exists_nonneg_add.mp h8
    rw [←e, show (8:ℝ)+z-1=7+z by ring,←sub_nonneg]
    field_simp
    ring_nf
    positivity

private theorem rowLogPositive (s : ℕ) (hs : 2 ≤ s) :
    0 ≤ Real.log ((s:ℝ)/((s:ℝ)-1)) := by
  have h1 : (1:ℝ) < s := by exact_mod_cast hs
  exact Real.log_nonneg ((one_le_div (sub_pos.mpr h1)).mpr (by linarith))

/-- The capped per-row log loss has two simultaneous affine majorants. -/
theorem rowBounds (n s : ℕ) (hn : 2 ≤ n) (hs : 2 ≤ s) :
    rowCost n s ≤ 1+0.551314*(1/(s:ℝ)) + 1.652736*(w s/(s:ℝ)) ∧
    rowCost n s ≤ (n:ℝ)*(1+1/(2*((n:ℝ)-1)))*(1/(s:ℝ)) := by
  have s1 : (1:ℝ) < s := by exact_mod_cast hs
  have n1 : (1:ℝ) < n := by exact_mod_cast hn
  have s0 : (0:ℝ) < s := by linarith
  have n0 : (0:ℝ) < n := by linarith
  have lg := logCharge s hs
  have minor : rowCost n s ≤ (s:ℝ)*Real.log ((s:ℝ)/((s:ℝ)-1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left s n) (rowLogPositive s hs)
  constructor
  · have env := growthEnvelope s (by omega)
    dsimp only [growthTime,growthCost] at env
    have factor := mul_le_mul_of_nonneg_left lg s0.le
    rw [show (s:ℝ)*((1+charge growthTime s/s)/s) = 1+charge growthTime s/s by field_simp] at factor
    have divEnv := div_le_div_of_nonneg_right env s0.le
    dsimp only [growthTime] at factor
    linarith only [minor,factor,divEnv,
      show ((0.551314:ℝ)+(2.20405-0.551314)*w s)/s =
        0.551314*(1/(s:ℝ))+1.652736*(w s/s) by ring]
  · have second := div_le_div_of_nonneg_right (chargeSecond s hs) s0.le
    have canc : (s:ℝ)/(2*((s:ℝ)-1))/s = 1/(2*((s:ℝ)-1)) := by field_simp
    rw [canc] at second
    have logb := lg.trans (div_le_div_of_nonneg_right (add_le_add_right second 1) s0.le)
    have minor' := mul_le_mul_of_nonneg_left logb (Nat.cast_nonneg (min s n))
    apply minor'.trans
    rw [←mul_div_assoc,mul_one_div]
    apply div_le_div_of_nonneg_right _ s0.le
    by_cases sn : s ≤ n
    · rw [min_eq_left sn]
      have hsn : (s:ℝ) ≤ n := by exact_mod_cast sn
      have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have s2 : (2:ℝ) ≤ s := by exact_mod_cast hs
      have hprod : 0 ≤ 2*((n:ℝ)-1)*((s:ℝ)-1)-1 := by
        nlinarith only [n2,s2,mul_nonneg (sub_nonneg.mpr n2) (sub_nonneg.mpr s2)]
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsn) hprod]
    · rw [min_eq_right (by omega : n ≤ s)]
      apply mul_le_mul_of_nonneg_left _ n0.le
      apply add_le_add_right
      have ns : (n:ℝ) ≤ s := by exact_mod_cast (show n ≤ s by omega)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Total prefix charge after deferring D, expressed using the full nonsingleton statistics. -/
theorem prefixCosts (W D : Finset I) (sub : D ⊆ W) (s : I → ℕ)
    (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) (n : ℕ) (hn : 2 ≤ n) :
    let r := ∑ i ∈ W, 1/(s i:ℝ)
    let u := ∑ i ∈ W, w (s i)/(s i:ℝ)
    let cost := ∑ i ∈ W \ D, rowCost n (s i)
    cost ≤ (W \ D).card+0.551314*(r-D.card/41)+1.652736*u ∧
      cost ≤ (n:ℝ)*(1+1/(2*((n:ℝ)-1)))*(r-D.card/41) := by
  dsimp only
  have terms (i) (hi : i ∈ W \ D) := rowBounds n (s i) hn (hs i (mem_sdiff.mp hi).1).1
  have first := sum_le_sum (fun i hi => (terms i hi).1)
  have second := sum_le_sum (fun i hi => (terms i hi).2)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum] at first second
  have mass := prefixReciprocal W D sub s hs
  have marked := sum_le_sum_of_subset_of_nonneg (s:=W \ D) (t:=W)
    (f:=fun i => w (s i)/(s i:ℝ)) sdiff_subset (fun i _ _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _))
  have n1 : (1:ℝ) < n := by exact_mod_cast hn
  exact ⟨by linarith,second.trans (mul_le_mul_of_nonneg_left mass (by positivity))⟩

omit [DecidableEq I] in
/-- Sum any supporting line valid for nonsingleton lists. -/
theorem sumLowerLine (W : Finset I) (s : I → ℕ)
    (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) (a b : ℝ)
    (per : ∀ k : ℕ, 2 ≤ k → k ≤ 41 → a*(1/(k:ℝ))+b ≤ w k/k) :
    a*(∑ i ∈ W, 1/(s i:ℝ))+b*W.card ≤ ∑ i ∈ W, w (s i)/(s i:ℝ) := by
  have h := sum_le_sum (fun i hi => per _ (hs i hi).1 (hs i hi).2)
  simpa only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_comm b] using h

omit [DecidableEq I] in
theorem sumUpperLine (W : Finset I) (s : I → ℕ)
    (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) (a b : ℝ)
    (per : ∀ k : ℕ, 2 ≤ k → k ≤ 41 → w k/k ≤ a*(1/(k:ℝ))+b) :
    (∑ i ∈ W, w (s i)/(s i:ℝ)) ≤ a*(∑ i ∈ W, 1/(s i:ℝ))+b*W.card := by
  have h := sum_le_sum (fun i hi => per _ (hs i hi).1 (hs i hi).2)
  simpa only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_comm b] using h

omit [DecidableEq I] in
theorem profileRange (W : Finset I) (s : I → ℕ) (hs : ∀ i ∈ W, 2 ≤ s i ∧ s i ≤ 41) :
    let r := ∑ i ∈ W, 1/(s i:ℝ)
    let u := ∑ i ∈ W, w (s i)/(s i:ℝ)
    W.card/41 ≤ r ∧ r ≤ W.card/2 ∧ 0 ≤ u ∧ u ≤ 0.133884*(W.card/2) := by
  dsimp only
  have per (i) (hi : i ∈ W) :
      1/(41:ℝ) ≤ 1/(s i:ℝ) ∧ 1/(s i:ℝ) ≤ 1/2 ∧ w (s i)/s i ≤ 0.133884/2 := by
    obtain ⟨lo,high⟩ := hs i hi
    have realLo : (2:ℝ) ≤ s i := by exact_mod_cast lo
    have low := one_div_le_one_div_of_le (by linarith : (0:ℝ) < s i)
      (by exact_mod_cast high : (s i:ℝ) ≤ 41)
    have high' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) realLo
    have coeff (n : ℕ) (h₂ : 2 ≤ n) : w n ≤ 0.133884 := by
      by_cases sm : n < 8
      · interval_cases n <;> norm_num [w]
      · rw [wTail _ (by omega)]; norm_num
    exact ⟨low,high',div_le_div₀ (by norm_num) (coeff _ lo) (by norm_num) realLo⟩
  have lo := sum_le_sum (fun i hi => (per i hi).1)
  have hi := sum_le_sum (fun i hi => (per i hi).2.1)
  have bound := sum_le_sum (fun i hi => (per i hi).2.2)
  simp only [sum_const,nsmul_eq_mul] at lo hi bound
  exact ⟨by linarith,by linarith,sum_nonneg (fun i _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _)),
    by linarith⟩

private theorem pairExpansion (W : Finset I) (x y : I → ℝ) :
    ∑ i ∈ W, ∑ j ∈ W.erase i, y i*x j =
      (∑ i ∈ W, y i)*(∑ i ∈ W, x i) - ∑ i ∈ W, y i*x i := by
  have rows (i) (hi : i ∈ W) : (∑ j ∈ W.erase i, y i*x j) =
      y i*(∑ j ∈ W, x j)-y i*x i := by
    rw [←mul_sum,←mul_sub]
    congr 1
    linarith only [sum_erase_add W x hi]
  rw [sum_congr rfl rows,sum_sub_distrib,sum_mul]

private theorem tripleExpansion (W : Finset I) (x y : I → ℝ) :
    ∑ i ∈ W, ∑ j ∈ W.erase i, ∑ k ∈ (W.erase i).erase j, y i*x j*x k =
      (∑ i ∈ W, y i)*((∑ i ∈ W, x i)^2-∑ i ∈ W, x i^2)
      - 2*(∑ i ∈ W, x i)*(∑ i ∈ W, y i*x i)+2*(∑ i ∈ W, y i*x i^2) := by
  let R := ∑ i ∈ W, x i
  let Q := ∑ i ∈ W, x i^2
  have rows (i) (hi : i ∈ W) :
      (∑ j ∈ W.erase i, ∑ k ∈ (W.erase i).erase j, y i*x j*x k) =
      y i*(R^2-Q)-2*R*(y i*x i)+2*(y i*x i^2) := by
    have hR : ∑ j ∈ W.erase i, x j = R-x i := by
      dsimp [R]; linarith only [sum_erase_add W x hi]
    have hQ : ∑ j ∈ W.erase i, x j^2 = Q-x i^2 := by
      dsimp [Q]; linarith only [sum_erase_add W (fun j => x j^2) hi]
    simp only [mul_assoc (y i),←mul_sum]
    have part := pairExpansion (W.erase i) x x
    simp only [←mul_sum] at part
    rw [part,hR]
    simp_rw [←sq]
    rw [hQ]
    ring
  rw [sum_congr rfl rows,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←sum_mul]

/-- Separate singleton rows before removing repeated indices in the two
marked moments. All statistics are computed from the actual finite row family. -/
theorem momentFloors (W : Finset I) (s : I → ℕ) (hs : ∀ i ∈ W, 0 < s i) :
    let B := W.filter fun i => s i = 1
    let N := W \ B
    let m : ℝ := B.card
    let r := ∑ i ∈ N, 1/(s i:ℝ)
    let u := ∑ i ∈ N, w (s i)/(s i:ℝ)
    let R := m+r
    let U := m+u
    max 0 (R*U-m-u/2) ≤ pairs W w s ∧
      max 0 (U*max 0 (R^2-m-r/2)-2*R*(m+u/2)+2*m) ≤ triples W w s := by
  let B := W.filter fun i => s i = 1
  let N := W \ B
  let m : ℝ := B.card
  let x := fun i => 1/(s i:ℝ)
  let y := fun i => w (s i)/(s i:ℝ)
  let r := ∑ i ∈ N, x i
  let u := ∑ i ∈ N, y i
  let R := m+r
  let U := m+u
  change max 0 (R*U-m-u/2) ≤ _ ∧ max 0 (U*max 0 (R^2-m-r/2)-2*R*(m+u/2)+2*m) ≤ _
  have x0 i : 0 ≤ x i := by dsimp [x]; positivity
  have y0 i : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have split (f : I → ℝ) (one : ∀ i ∈ B, f i = 1) : ∑ i ∈ W, f i = m + ∑ i ∈ N, f i := by
    have hB : ∑ i ∈ B, f i = m := by simpa [m] using sum_congr rfl one
    dsimp [N]
    linarith only [hB,sum_sdiff (f:=f) (filter_subset (fun i => s i = 1) W)]
  have xb {i} (hi : i ∈ B) : x i = 1 := by simp [x,(mem_filter.mp hi).2]
  have yb {i} (hi : i ∈ B) : y i = 1 := by simp [y,(mem_filter.mp hi).2,w]
  have half {i} (hi : i ∈ N) : x i ≤ 1/2 := by
    obtain ⟨iw,ib⟩ := mem_sdiff.mp hi
    have ne : s i ≠ 1 := fun h => ib (mem_filter.mpr ⟨iw,h⟩)
    have hp := hs i iw
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ s i by omega))
  have sumx : ∑ i ∈ W, x i = R := split x (fun _ h => xb h)
  have sumy : ∑ i ∈ W, y i = U := split y (fun _ h => yb h)
  have Q : (∑ i ∈ W, x i^2) ≤ m+r/2 := by
    rw [split _ (fun i h => by simp [xb h])]
    have bound := sum_le_sum (fun i (hi : i ∈ N) => mul_le_mul_of_nonneg_left (half hi) (x0 i))
    simp only [←sum_mul,←sq] at bound
    dsimp [r]; linarith only [bound]
  have D : (∑ i ∈ W, y i*x i) ≤ m+u/2 := by
    rw [split _ (fun i h => by simp [xb h,yb h])]
    have bound := sum_le_sum (fun i (hi : i ∈ N) => mul_le_mul_of_nonneg_left (half hi) (y0 i))
    rw [←sum_mul] at bound
    dsimp [u]; linarith only [bound]
  have E : m ≤ ∑ i ∈ W, y i*x i^2 := by
    rw [split _ (fun i h => by simp [xb h,yb h])]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => mul_nonneg (y0 i) (sq_nonneg _)))
  have RR : (∑ i ∈ W, x i^2) ≤ R^2 := by
    have h : ∀ i ∈ W, x i^2 ≤ x i*R := by
      intro i hi
      rw [sq]
      apply mul_le_mul_of_nonneg_left _ (x0 i)
      rw [←sumx]
      exact single_le_sum (fun j _ => x0 j) hi
    have h' := sum_le_sum h
    rwa [←sum_mul,sumx,←sq] at h'
  have pair := pairExpansion W x y
  have triple := tripleExpansion W x y
  change max 0 (R*U-m-u/2) ≤ pairs W w s ∧ _
  have peq : pairs W w s = U*R-∑ i ∈ W, y i*x i := by
    rw [pairs_eq_nested,←sumx,←sumy,←pair]
    simp [x,y,div_eq_mul_inv,mul_assoc]
  have teq : triples W w s = U*(R^2-∑ i ∈ W, x i^2)-2*R*(∑ i ∈ W, y i*x i)
      +2*(∑ i ∈ W, y i*x i^2) := by
    rw [←sumx,←sumy,←triple,triples]
    simp [x,y,div_eq_mul_inv,mul_assoc]
  have p0 : 0 ≤ pairs W w s := by
    rw [pairs_eq_nested]
    exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => div_nonneg (y0 i) (Nat.cast_nonneg _)))
  have t0 : 0 ≤ triples W w s := by
    unfold triples
    exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => sum_nonneg (fun k _ =>
      div_nonneg (div_nonneg (y0 i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  have R0 : 0 ≤ R := sumx ▸ sum_nonneg (fun i _ => x0 i)
  have U0 : 0 ≤ U := sumy ▸ sum_nonneg (fun i _ => y0 i)
  have bound : max 0 (R^2-m-r/2) ≤ R^2-∑ i ∈ W, x i^2 := max_le (sub_nonneg.mpr RR) (by linarith)
  exact ⟨max_le p0 (by linarith only [peq,D]),max_le t0 (by
    nlinarith only [teq,mul_le_mul_of_nonneg_left bound U0,mul_le_mul_of_nonneg_left D R0,E])⟩

end TriangleFreeTransition.Cap79Profile
