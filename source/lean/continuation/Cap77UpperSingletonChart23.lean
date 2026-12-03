import Cap77UpperSingleton
import Cap77ErasureMean

namespace TriangleFreeTransition.Cap77UpperSingletonChart23

open Finset UpperCount Cap77SingletonLarge Cap77UpperSingleton Cap77ErasureMean Cap77MarkedMiss
open Cap77AdversaryPositive Cap77RebalancedGraph UpperBinomial
open private widthData finiteBinomial from Cap77UpperSingleton
open private padZero from UpperBinomial
open private replicateExpansion from Cap77ZeroFibre

private structure Witness where
  slope : ℕ
  intercept : ℤ
  cutoff : ℕ
  deriving Inhabited

private def grid : Array (Array Witness) := #[
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨19,(-59392),1340⟩, ⟨19,(-59392),1330⟩, ⟨18,(-26207),1315⟩, ⟨18,(-26207),1301⟩, ⟨18,(-26207),1287⟩, ⟨18,(-26207),1272⟩, ⟨18,(-26207),1258⟩, ⟨2,914970,1244⟩, ⟨2,914970,1230⟩, ⟨2,914970,1216⟩, ⟨2,914970,1202⟩, ⟨2,914970,1189⟩, ⟨2,914970,1175⟩, ⟨2,914970,1161⟩, ⟨2,914970,1148⟩, ⟨2,914970,1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨18,(-60367),1312⟩, ⟨17,(-27606),1301⟩, ⟨17,(-27606),1287⟩, ⟨17,(-27606),1272⟩, ⟨17,(-27606),1258⟩, ⟨17,(-27606),1244⟩, ⟨17,(-27606),1230⟩, ⟨2,909894,1216⟩, ⟨2,909894,1202⟩, ⟨2,909894,1189⟩, ⟨2,909894,1175⟩, ⟨2,909894,1161⟩, ⟨2,909894,1148⟩, ⟨2,909894,1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨17,(-61343),1285⟩, ⟨16,(-29155),1272⟩, ⟨16,(-29155),1258⟩, ⟨16,(-29155),1244⟩, ⟨16,(-29155),1230⟩, ⟨16,(-29155),1216⟩, ⟨16,(-29155),1202⟩, ⟨16,(-29155),1189⟩, ⟨2,904179,1175⟩, ⟨2,904179,1161⟩, ⟨2,904179,1148⟩, ⟨2,904179,1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨16,(-62318),1258⟩, ⟨15,(-30873),1244⟩, ⟨15,(-30873),1230⟩, ⟨15,(-30873),1216⟩, ⟨15,(-30873),1202⟩, ⟨15,(-30873),1189⟩, ⟨15,(-30873),1175⟩, ⟨15,(-30873),1161⟩, ⟨15,(-30873),1148⟩, ⟨2,897699,1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨15,(-63294),1232⟩, ⟨14,(-32786),1230⟩, ⟨14,(-32786),1216⟩, ⟨14,(-32786),1202⟩, ⟨14,(-32786),1189⟩, ⟨14,(-32786),1175⟩, ⟨14,(-32786),1161⟩, ⟨14,(-32786),1148⟩, ⟨14,(-32786),1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨14,(-64269),1205⟩, ⟨13,(-34921),1202⟩, ⟨13,(-34921),1189⟩, ⟨13,(-34921),1175⟩, ⟨13,(-34921),1161⟩, ⟨13,(-34921),1148⟩, ⟨13,(-34921),1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨13,(-65245),1179⟩, ⟨12,(-37303),1175⟩, ⟨12,(-37303),1161⟩, ⟨12,(-37303),1148⟩, ⟨12,(-37303),1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨11,(-39952),1153⟩, ⟨11,(-39952),1148⟩, ⟨11,(-39952),1134⟩],
  #[⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨10,(-42196),1128⟩],
]

private def witness (h k : ℕ) := (grid[h]!)[k]!
private def rMin (h : ℕ) : ℚ := (h:ℚ)/2 + ((53-h:ℕ):ℚ)/40
private def left (h k : ℕ) : ℚ := max (rMin h) ((k:ℚ)/4)
private def right (k : ℕ) : ℚ := ((k+1:ℕ):ℚ)/4
private def a (h k : ℕ) : ℚ := (witness h k).slope
private def b (h k : ℕ) : ℚ := ((witness h k).intercept:ℚ)/1000000
private def cutoff (h k : ℕ) : ℚ := ((witness h k).cutoff:ℚ)/1000
private def bins (h : ℕ) := 16-h

private def logHi (t : ℕ) : ℚ :=
  ((Cap77WidthChart.rowTicks[t-2]!).logCostHi:ℚ)/(Cap77WidthChart.scale*(t:ℚ))

private def loss (h k : ℕ) : ℚ :=
  a h k*(right k-(h:ℚ)/2)+b h k*(53-h:ℕ)+2*(h:ℚ)*logHi 2

private def phiQ (j : ℕ) : ℚ := (Cap77WidthChart.markNat j:ℚ)/1000000
private def shareQ (j : ℕ) : ℚ := phiQ (j+1)/((j+1:ℕ):ℚ)

private def test (n t : ℕ) (p : ℚ) (payoff : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range t, ((n.factorial/(j.factorial*(n-j).factorial):ℕ):ℚ)*p^j*(1-p)^(n-j)*payoff j

private def priceQ (r : ℚ) : ℚ :=
  0.07575+0.00368919*23+0.001237*23*(22+r)+0.000004*23*((22+r)^2-22-r/2)

private noncomputable def priceR (r : ℝ) : ℝ :=
  0.07575+0.00368919*23+0.001237*23*(22+r)+0.000004*23*((22+r)^2-22-r/2)

private def rowsFit (h k : ℕ) : Bool :=
  (List.range 38).all fun i =>
    let s := i+3
    decide (((min (bins h) (s-1):ℕ):ℚ)*logHi (s-1) ≤ a h k/(s:ℚ)+b h k)

private def validCell (h k : ℕ) : Bool :=
  if right k ≤ rMin h then true else
    rowsFit h k && decide (0 ≤ loss h k) &&
    decide (0 ≤ cutoff h k ∧ cutoff h k ≤ 17) &&
    decide (test 40 8 (cutoff h k/40) phiQ ≤ priceQ (left h k)) &&
    decide (cutoff h k*test (bins h) 7 (Cap79Probability.prob (loss h k) (bins h)) shareQ ≤ priceQ (left h k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem chartVerified : (List.range 9).all (fun h => (List.range 21).all (validCell h)) = true := by
  decide +kernel

private theorem chartFacts {h k : ℕ} (hh : h ≤ 8) (hk : k ≤ 20) (inside : rMin h < right k) :
    rowsFit h k = true ∧ 0 ≤ loss h k ∧
    (0 ≤ cutoff h k ∧ cutoff h k ≤ 17) ∧
    test 40 8 (cutoff h k/40) phiQ ≤ priceQ (left h k) ∧
    cutoff h k*test (bins h) 7 (Cap79Probability.prob (loss h k) (bins h)) shareQ ≤ priceQ (left h k) := by
  have t := List.all_eq_true.mp chartVerified h (List.mem_range.mpr (by omega))
  have t' := List.all_eq_true.mp t k (List.mem_range.mpr (by omega))
  simp only [validCell,ite_eq_right (not_le.mpr inside),Bool.and_eq_true,decide_eq_true_eq] at t'
  exact ⟨t'.1.1.1.1,t'.1.1.1.2,t'.1.1.2,t'.1.2,t'.2⟩

private theorem minimumMonotone (h : ℕ) (hh : h ≤ 53) : ((rMin h:ℚ):ℝ) =
    (h:ℝ)/2+(53-(h:ℝ))/40 := by
  simp [rMin,Nat.cast_sub hh]

private theorem leftCast (h k : ℕ) : ((left h k:ℚ):ℝ) = max ((rMin h:ℚ):ℝ) ((k:ℝ)/4) := by
  simp [left,Rat.cast_max]

private theorem rightCast (k : ℕ) : ((right k:ℚ):ℝ) = ((k:ℝ)+1)/4 := by
  simp [right]

private theorem priceCast (r : ℚ) : ((priceQ r:ℚ):ℝ) = priceR (r:ℝ) := by
  unfold priceQ priceR
  push_cast
  norm_num

private theorem priceMono {r t : ℝ} (t0 : 0 ≤ t) (h : t ≤ r) : priceR t ≤ priceR r := by
  unfold priceR
  have sq := pow_le_pow_left₀ (show 0 ≤ 22+t by linarith) (show 22+t ≤ 22+r by linarith) 2
  linarith only [sq,h]

private theorem phiCast (n : ℕ) (hn : n < 8) : ((phiQ n:ℚ):ℝ) = phi n := by
  interval_cases n <;> norm_num [phiQ,phi,w,Cap77WidthChart.markNat]

private theorem shareCast (n : ℕ) (hn : n < 7) : ((shareQ n:ℚ):ℝ) = share w n := by
  interval_cases n <;> norm_num [shareQ,phiQ,phi,share,w,Cap77WidthChart.markNat]

private theorem testCast (n t : ℕ) (p : ℚ) (f : ℕ → ℚ) (F : ℕ → ℝ)
    (ht : t ≤ n+1) (tail : ∀ j, t ≤ j → F j = 0)
    (small : ∀ j, j < t → ((f j:ℚ):ℝ) = F j) :
    ((test n t p f:ℚ):ℝ) = Cap79Prefix.binomial n (p:ℝ) F := by
  rw [finiteBinomial n t _ F ht tail]
  unfold test
  push_cast
  apply sum_congr rfl
  intro j hj
  rw [small j (mem_range.mp hj)]

/-- Pad with zero-success coordinates before smoothing at the same total mean. -/
private theorem paddedBinomial (n : ℕ) (A : ℝ) (hn : 0 < n) (hn40 : n ≤ 40)
    (hA0 : 0 ≤ A) (hAn : A ≤ (n : ℝ)) :
    Cap79Prefix.binomial n (A / (n : ℝ)) UpperCount.phi ≤
      Cap79Prefix.binomial 40 (A / 40) UpperCount.phi := by
  let p := List.replicate (40 - n) (0 : ℝ) ++ List.replicate n (A / (n : ℝ))
  have len : p.length = 40 := by simp [p, Nat.sub_add_cancel hn40]
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have cap : A ≤ (40 : ℝ) := hAn.trans (by exact_mod_cast hn40)
  have coord (a : ℝ) (ha : a ∈ p) : 0 ≤ a ∧ a ≤ 1 := by
    change a ∈ List.replicate (40 - n) 0 ++ List.replicate n (A / (n : ℝ)) at ha
    rcases List.mem_append.mp ha with hz | hn
    · have eq : a = 0 := (List.mem_replicate.mp hz).2
      simp [eq]
    · have eq : a = A / (n : ℝ) := (List.mem_replicate.mp hn).2
      rw [eq]
      exact ⟨div_nonneg hA0 np.le, (div_le_one np).mpr hAn⟩
  have total : p.sum = (p.length : ℝ) * (A / 40) := by
    rw [len]
    simp only [p, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    field_simp [np.ne']; ring
  have cmp := UpperBinomial.bernoulli_le_binomial p UpperCount.phi (A / 40)
    UpperCount.phiConvex (fun a ha => (coord a ha).1) (fun a ha => (coord a ha).2)
    (div_nonneg hA0 (by norm_num)) ((div_le_one (by norm_num)).mpr cap) total
  rw [len] at cmp
  change UpperBinomial.bernoulli
    (List.replicate (40 - n) 0 ++ List.replicate n (A / (n : ℝ))) UpperCount.phi 0 ≤
      Cap79Prefix.binomial 40 (A / 40) UpperCount.phi at cmp
  simpa only [padZero, replicateExpansion] using cmp

variable {I : Type*} [DecidableEq I]

private theorem widthStats (U : Finset I) (L : I → Finset (Fin 40))
    (degree : U.card = 76) (singles : (singletonRows U L).card = 23)
    (pos : ∀ i ∈ U, 0 < (L i).card) :
    let h := (binaryRows U L).card
    let r := ∑ i ∈ U \ singletonRows U L, 1/((L i).card:ℝ)
    h ≤ 53 ∧ (wideRows U L).card = 53-h ∧ ((rMin h:ℚ):ℝ) ≤ r ∧
      (∑ i ∈ wideRows U L, 1/((L i).card:ℝ)) = r-(h:ℝ)/2 := by
  let S := singletonRows U L
  let N := U \ S
  let B := binaryRows U L
  let W := wideRows U L
  let x (i : I) := 1/((L i).card:ℝ)
  change B.card ≤ 53 ∧ W.card = 53-B.card ∧ ((rMin B.card:ℚ):ℝ) ≤ ∑ i ∈ N, x i ∧ _
  have sub : S ⊆ U := filter_subset ..
  have bsub : B ⊆ N := by
    intro i hi
    obtain ⟨hu,hw⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hu, fun hs => by have h := (mem_filter.mp hs).2; omega⟩
  have wideEq : W = N \ B := by
    ext i
    simp only [W,wideRows,N,S,B,mem_sdiff,mem_union,not_or]
    tauto
  have cardN : N.card = 53 := by rw [card_sdiff_of_subset sub,degree,singles]
  have hB : B.card ≤ 53 := (card_le_card bsub).trans_eq cardN
  have cardW : W.card = 53-B.card := by rw [wideEq,card_sdiff_of_subset bsub,cardN]
  have bw : (∑ i ∈ B, x i) = B.card/2 := by
    calc
      _ = ∑ _ ∈ B, (1:ℝ)/2 := sum_congr rfl (fun i hi => by dsimp [x]; rw [(mem_filter.mp hi).2]; norm_num)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  have eq := sum_sdiff (f:=x) bsub
  rw [←wideEq,bw] at eq
  have small (i : I) (hi : i ∈ W) : (1:ℝ)/40 ≤ x i := by
    have iu : i ∈ U := (mem_sdiff.mp hi).1
    have hp : (0:ℝ) < (L i).card := by exact_mod_cast pos i iu
    have cap : ((L i).card:ℝ) ≤ 40 := by exact_mod_cast (by simpa using (L i).card_le_univ : (L i).card ≤ 40)
    exact one_div_le_one_div_of_le hp cap
  have lows := sum_le_sum small
  simp only [sum_const,nsmul_eq_mul,cardW,Nat.cast_sub hB,Nat.cast_ofNat] at lows
  refine ⟨hB,cardW,?_,?_⟩
  · rw [minimumMonotone B.card hB]; linarith only [eq,lows]
  · change (∑ i ∈ W, x i) = (∑ i ∈ N, x i) - (B.card:ℝ)/2
    linarith only [eq]

omit [DecidableEq I] in
private theorem forcedCap (U : Finset I) (L : I → Finset (Fin 40))
    (singles : (singletonRows U L).card = 23) : (forcedLabels U L).card ≤ 23 := by
  calc
    _ ≤ ∑ i ∈ singletonRows U L, (L i).card := card_biUnion_le
    _ = ∑ _ ∈ singletonRows U L, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
    _ = 23 := by simp [singles]

private theorem logBound {t : ℕ} (ht : 2 ≤ t) (top : t ≤ 40) :
    Cap79Mean.logCost t ≤ ((logHi t:ℚ):ℝ) := by
  have use := (Cap77WidthChart.rowLogs (k:=t-2) (by omega)).2.1
  rw [Nat.sub_add_cancel ht] at use
  unfold Cap79Mean.logCost logHi
  push_cast
  rw [←div_div]
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < t by omega))).mpr
  simpa only [mul_comm (t:ℝ)] using use

private theorem rowFitSound {h k s : ℕ} (fit : rowsFit h k = true) (lo : 3 ≤ s) (hi : s ≤ 40) :
    ((min (bins h) (s-1):ℕ):ℝ)*Cap79Mean.logCost (s-1) ≤ (((a h k:ℚ):ℝ)/(s:ℝ))+((b h k:ℚ):ℝ) := by
  have ok := List.all_eq_true.mp fit (s-3) (List.mem_range.mpr (by omega))
  rw [show s-3+3=s by omega] at ok
  have r : ((min (bins h) (s-1):ℕ):ℚ)*logHi (s-1) ≤ a h k/(s:ℚ)+b h k :=
    of_decide_eq_true ok
  have rp := (Rat.cast_le (K := ℝ)).mpr r
  push_cast at rp
  apply le_trans (mul_le_mul_of_nonneg_left (logBound (by omega) (by omega)) (Nat.cast_nonneg _))
  simpa only [Nat.cast_min] using rp

private theorem expLogCost {s : ℕ} (hs : 2 ≤ s) :
    Real.exp (-Cap79Mean.logCost s) = retention s := by
  have one : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  unfold Cap79Mean.logCost retention
  rw [Real.exp_neg,Real.exp_log (div_pos (by linarith : 0 < (s:ℝ)) (by linarith : 0 < (s:ℝ)-1)), inv_div,
    Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]

set_option maxHeartbeats 600000 in
private theorem geometric (U : Finset I) (L : I → Finset (Fin 40)) (h k : ℕ)
    (hc : h ≤ 8) (widths : ∀ i ∈ U, 0 < (L i).card)
    (wCard : (wideRows U L).card = 53-h) (fit : rowsFit h k = true) (loss0 : 0 ≤ loss h k)
    (recip : (∑ i ∈ wideRows U L, 1/((L i).card:ℝ)) ≤ (((right k:ℚ):ℝ) - (h:ℝ)/2)) :
    let j := bins h
    let p : ℝ := Cap79Probability.prob (loss h k) j
    (0 ≤ p ∧ p ≤ 1) ∧
    p^j ≤ (1/2:ℝ)^(2*h) * ∏ i ∈ wideRows U L, retention ((L i).card-1)^min j ((L i).card-1) := by
  dsimp only
  let j := bins h
  let p : ℝ := Cap79Probability.prob (loss h k) j
  change (0 ≤ p ∧ p ≤ 1) ∧ p^j ≤ _
  have hj : 0 < j := by unfold j bins; omega
  have prob := Cap79Probability.prob_spec (loss h k) j loss0 hj
  have hp0 : 0 ≤ p := by
    have v := (Rat.cast_le (K:=ℝ)).mpr prob.1
    push_cast at v
    exact v
  have hp1 : p ≤ 1 := by
    have v := (Rat.cast_le (K:=ℝ)).mpr prob.2.1
    push_cast at v
    exact v
  refine ⟨⟨hp0,hp1⟩,?_⟩
  let W := wideRows U L
  let s (i : I) := (L i).card
  let cost (i : I) := ((min j (s i-1):ℕ):ℝ)*Cap79Mean.logCost (s i-1)
  have wideWidth (i : I) (hi : i ∈ W) : 3 ≤ s i ∧ s i ≤ 40 := by
    obtain ⟨iu,ex⟩ := mem_sdiff.mp hi
    have ne1 : s i ≠ 1 := fun e => ex (mem_union_left _ (mem_filter.mpr ⟨iu,e⟩))
    have ne2 : s i ≠ 2 := fun e => ex (mem_union_right _ (mem_filter.mpr ⟨iu,e⟩))
    have p : 0 < s i := widths i iu
    exact ⟨by omega,by simpa [s] using (L i).card_le_univ⟩
  have each (i : I) (hi : i ∈ W) := rowFitSound fit (wideWidth i hi).1 (wideWidth i hi).2
  have wideCost : (∑ i ∈ W, cost i) ≤ ((a h k:ℚ):ℝ)*(((right k:ℚ):ℝ)-(h:ℝ)/2)+((b h k:ℚ):ℝ)*(53-h:ℕ) := by
    have sum := sum_le_sum each
    change (∑ i ∈ W, cost i) ≤ ∑ i ∈ W, (((a h k:ℚ):ℝ)/(s i:ℝ)+((b h k:ℚ):ℝ)) at sum
    have a0 : (0:ℝ) ≤ ((a h k:ℚ):ℝ) := by unfold a; positivity
    have factor := mul_le_mul_of_nonneg_left recip a0
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,←mul_sum] at sum
    rw [show W.card = 53-h from wCard] at sum
    simp only [one_div] at factor
    linarith only [sum,factor]
  have bh : 2*(h:ℝ)*Cap79Mean.logCost 2 ≤ 2*(h:ℝ)*((logHi 2:ℚ):ℝ) :=
    mul_le_mul_of_nonneg_left (logBound (by decide) (by decide)) (by positivity)
  have sumCost : (∑ i ∈ W, cost i) + 2*(h:ℝ)*Cap79Mean.logCost 2 ≤ ((loss h k:ℚ):ℝ) := by
    unfold loss
    push_cast
    linarith only [wideCost,bh]
  have pp := pow_le_pow_left₀ hp0 prob.2.2 j
  rw [←Real.exp_natCast_mul] at pp
  have j0 : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have ex : (j:ℝ)*(-((loss h k:ℚ):ℝ)/(j:ℝ)) = -((loss h k:ℚ):ℝ) := by field_simp
  rw [ex] at pp
  calc
    p^j ≤ Real.exp (-((loss h k:ℚ):ℝ)) := pp
    _ ≤ Real.exp (-(2*(h:ℝ)*Cap79Mean.logCost 2 + ∑ i ∈ W, cost i)) :=
      Real.exp_le_exp.mpr (by linarith only [sumCost])
    _ = _ := by
      rw [neg_add,Real.exp_add,←sum_neg_distrib,Real.exp_sum]
      have bin : Real.exp (-(2*(h:ℝ)*Cap79Mean.logCost 2)) = (1/2:ℝ)^(2*h) := by
        rw [show -(2*(h:ℝ)*Cap79Mean.logCost 2) = ((2*h:ℕ):ℝ)*(-Cap79Mean.logCost 2) by push_cast; ring,
          Real.exp_natCast_mul, expLogCost (by decide : 2 ≤ 2)]
        norm_num [retention]
      rw [bin]
      congr 1
      apply prod_congr rfl
      intro i hi
      have hs := (wideWidth i hi).1
      unfold cost
      rw [←mul_neg,Real.exp_natCast_mul,expLogCost (by omega : 2 ≤ s i-1)]


open private atLeastUnit from Cap77SingletonLarge

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The degree-76 original upper price pays every fibre with exactly 23
singleton rows, including arbitrary repetitions and arbitrary overlaps. -/
theorem rawTwentyThree (U : Finset I) (degree : U.card = 76) (L : I → Finset (Fin 40))
    (singles : (singletonRows U L).card = 23) :
    Pays U L (price76 U (fun i => (L i).card)) := by
  classical
  by_cases positive : ∀ i ∈ U, 0 < (L i).card
  swap
  · exact emptyPays U L _ positive
  let r := ∑ i ∈ U \ singletonRows U L, 1/((L i).card:ℝ)
  let h := (binaryRows U L).card
  obtain ⟨r0,_,floor⟩ := widthData U L degree positive
  obtain ⟨maxH,wideCard,rBound,rWide⟩ := widthStats U L degree singles positive
  change ((rMin h:ℚ):ℝ) ≤ r at rBound
  simp only [singles,Nat.cast_ofNat] at floor
  have price : priceR r ≤ price76 U (fun i => (L i).card) := by
    simpa only [priceR,show (23:ℝ)-1=22 by norm_num] using floor
  by_cases unit : (21:ℝ)/4 ≤ r
  · apply atLeastUnit
    exact (show (1:ℝ) ≤ priceR (21/4) by norm_num [priceR]).trans
      ((priceMono (by norm_num) unit).trans price)
  have high : r < (21:ℝ)/4 := lt_of_not_ge unit
  have h8 : h ≤ 8 := by
    rw [minimumMonotone h maxH] at rBound
    by_contra hn
    have big : (9:ℝ) ≤ h := by exact_mod_cast (by omega : 9 ≤ h)
    linarith only [high,rBound,big]
  let k := ⌊4*r⌋₊
  have cutLow : (k:ℝ)/4 ≤ r := by
    have fl := Nat.floor_le (show 0 ≤ 4*r from mul_nonneg (by norm_num) r0)
    have f : (k:ℝ) ≤ 4*r := fl
    linarith only [f]
  have cutHigh : r < ((right k:ℚ):ℝ) := by
    have hh := Nat.lt_floor_add_one (4*r)
    change 4*r < (k:ℝ)+1 at hh
    rw [rightCast]
    linarith only [hh]
  have k20 : k ≤ 20 := by
    have kp : (k:ℝ) < 21 := by linarith only [cutLow,high]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast kp)
  have arc : rMin h < right k := (Rat.cast_lt (K:=ℝ)).mp (rBound.trans_lt cutHigh)
  obtain ⟨goodRows,lossPos,cutoffRange,directQ,markQ⟩ := chartFacts h8 k20 arc
  let target := priceR ((left h k:ℚ):ℝ)
  have leftLo : (0:ℝ) ≤ ((left h k:ℚ):ℝ) := by
    rw [leftCast]
    exact (by positivity : (0:ℝ) ≤ (k:ℝ)/4).trans (le_max_right ..)
  have leftHi : ((left h k:ℚ):ℝ) ≤ r := by rw [leftCast]; exact max_le rBound cutLow
  have payment := (priceMono leftLo leftHi).trans price
  let A : ℝ := cutoff h k
  let j := bins h
  let p : ℝ := Cap79Probability.prob (loss h k) j
  let alpha := Cap79Prefix.binomial j p (share w)
  let n := (eligible U L).card
  have pos : ∀ i ∈ U, (L i).Nonempty := fun i hi => card_pos.mp (positive i hi)
  have condLo : 17 ≤ n := by
    have f := forcedCap U L singles
    unfold n
    rw [eligibleExact U L pos,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have n40 : n ≤ 40 := by simpa [n] using card_le_univ (eligible U L)
  have nz : 0 < n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast nz
  have A0 : 0 ≤ A := by
    have bound := (Rat.cast_le (K:=ℝ)).mpr cutoffRange.1
    simpa only [Rat.cast_zero] using bound
  have An : A ≤ (n:ℝ) := by
    have bound := (Rat.cast_le (K:=ℝ)).mpr cutoffRange.2
    have b : A ≤ (17:ℝ) := by simpa only [Rat.cast_ofNat] using bound
    exact b.trans (by exact_mod_cast condLo)
  have j7 : 7 ≤ j := by unfold j bins; omega
  have rCharge : (∑ i ∈ wideRows U L, 1/((L i).card:ℝ)) ≤ (((right k:ℚ):ℝ)-(h:ℝ)/2) := by
    rw [rWide]
    exact sub_le_sub_right cutHigh.le _
  obtain ⟨pRange, pGeo⟩ := geometric U L h k h8 positive wideCard goodRows lossPos rCharge
  change (0 ≤ p ∧ p ≤ 1) at pRange
  have alpha0 : 0 ≤ alpha := by
    unfold alpha Cap79Prefix.binomial
    exact sum_nonneg fun k _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pRange.1 _))
        (pow_nonneg (sub_nonneg.mpr pRange.2) _)) (div_nonneg (wNonneg _) (Nat.cast_nonneg _))
  have direct : Cap79Prefix.binomial n (A/(n:ℝ)) phi ≤ target := by
    refine (paddedBinomial n A nz n40 A0 An).trans ?_
    have check := (Rat.cast_le (K := ℝ)).mpr directQ
    rw [testCast 40 8 _ phiQ phi (by decide) phiTail phiCast,priceCast] at check
    simpa only [A,target,Rat.cast_div,Rat.cast_ofNat] using check
  have tail : ∀ j, 7 ≤ j → share w j = 0 := by
    intro j hj
    simp [share,wTail _ (by omega : 8 ≤ j+1)]
  have fee : (n:ℝ)*(A/(n:ℝ))*alpha+2*(h:ℝ)*0 ≤ target := by
    rw [mul_zero,add_zero,mul_div_cancel₀ _ np.ne']
    have check := (Rat.cast_le (K := ℝ)).mpr markQ
    rw [Rat.cast_mul,testCast j 7 _ shareQ (share w) (by omega) tail shareCast,priceCast] at check
    exact check
  have localBound : ∀ c ∈ eligible U L, ∃ (j' : ℕ) (p' : ℝ),
      j' ≤ 39 - ((forcedLabels U L).card + Cap77Narrow.incidence (binaryRows U L) L c) ∧
      (0 ≤ p' ∧ p' ≤ 1) ∧
      p'^j' ≤ (1/2:ℝ)^(min j' 2*((binaryRows U L).card - Cap77Narrow.incidence (binaryRows U L) L c)) *
        (∏ i ∈ wideRows U L, retention ((L i).card-1)^min j' ((L i).card-1)) ∧
      (1/2:ℝ)^Cap77Narrow.incidence (binaryRows U L) L c *
        max (Cap79Prefix.binomial j' p' (share w)-alpha) 0 ≤
          (Cap77Narrow.incidence (binaryRows U L) L c:ℝ)*0 := by
    intro c _
    let t := Cap77Narrow.incidence (binaryRows U L) L c
    have th : t ≤ h := card_filter_le ..
    have f := forcedCap U L singles
    refine ⟨j,p,?_,pRange,?_,?_⟩
    · change j ≤ 39-((forcedLabels U L).card+t)
      unfold j bins
      omega
    · change p^j ≤ (1/2:ℝ)^(min j 2*(h-t)) * _
      apply pGeo.trans
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by unfold retention; positivity)
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      rw [min_eq_right (by omega : 2 ≤ j)]
      omega
    · simp [alpha]
  have paid := Cap77ErasureMean.conditionalPayment U L pos target (A/(n:ℝ)) alpha 0
    ⟨div_nonneg A0 np.le,(div_le_one np).mpr An⟩ alpha0 le_rfl direct fee localBound
  unfold Pays at paid ⊢
  exact paid.trans (mul_le_mul_of_nonneg_left payment (prod_nonneg fun _ _ => Nat.cast_nonneg _))

end TriangleFreeTransition.Cap77UpperSingletonChart23
