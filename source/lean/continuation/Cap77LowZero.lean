import Cap77LowZeroChart
import Cap77ZeroChart

namespace TriangleFreeTransition.Cap77LowZero
open Finset UpperCount Cap77WidthChart Cap77WidthPlanes Cap77ZeroFibre

private theorem lowCover (t : Tree) (b : Box) {r c : ℝ} (inside : Inside b r c)
    (ok : Cap77LowZeroChart.checked b t = true) :
    ∃ z v, Inside z r c ∧ Cap77LowZeroChart.leaf z v = true := by
  induction t generalizing b with
  | leaf w => exact ⟨b,w,inside,ok⟩
  | fork t u l r' =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rcases splitCover inside with hl | hr
    · exact l (split b).1 hl left
    · exact r' (split b).2 hr right

private theorem leafFacts {b : Box} {v : Witness} (ok : Cap77LowZeroChart.leaf b v = true) :
    prob v ≤ 1 ∧ 0 ≤ taylor b.ch ∧ 39*prob v ≤ 40*taylor b.ch^256 ∧
      Cap77WidthChart.bernstein v ≤ upper v ∧ (1:ℚ)/2 ≤ b.rl ∧ upper v ≤ Cap77LowZeroChart.head b v ∧
      ∀ k : ℕ, k < 39 → upper v ≤ Cap77LowZeroChart.head b v+75*Cap77LowZeroChart.rowPrice b v k := by
  simp only [Cap77LowZeroChart.leaf,leafHead,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨range,poly⟩,bound⟩,mass⟩,left⟩,dummy⟩,pay⟩ := ok
  refine ⟨?_,poly,?_,?_,left,dummy,pay⟩
  · unfold prob
    exact (div_le_one (by decide : (0:ℚ) < scale)).2 (by exact_mod_cast range)
  · let t := taylor b.ch
    have d : (0:ℚ) < t.den := by exact_mod_cast t.den_pos
    have ds : (0:ℚ) < scale := by norm_num [scale]
    have raw : (39:ℚ)*v.prob*(t.den:ℚ)^256 ≤ 40*(scale:ℚ)*(t.num:ℚ)^256 := by
      exact_mod_cast (show (39:ℤ)*v.prob*(t.den:ℤ)^256 ≤ 40*(scale:ℤ)*t.num^256 from bound)
    change (39:ℚ)*((v.prob:ℚ)/scale) ≤ 40*t^256
    conv_rhs => rw [← t.num_div_den,div_pow]
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ ds (pow_pos d 256)]
    linarith only [raw]
  · have eq : fastNumerator v.prob = numerator v.prob := by
      simp only [fastNumerator,numerator,Nat.choose_eq_descFactorial_div_factorial]
    rw [eq] at mass
    unfold Cap77WidthChart.bernstein upper
    have real : (numerator v.prob:ℚ) ≤ (v.markUpper:ℚ)*1000000*(scale:ℚ)^38 := by exact_mod_cast mass
    apply (div_le_iff₀ (by norm_num [scale] : (0:ℚ) < 1000000*(scale:ℚ)^39)).2
    calc _ ≤ _ := real
         _ = _ := by norm_num [scale]; ring

private theorem minInterval {a l x h : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    min (a*l) (a*h) ≤ a*x := by
  rcases le_total 0 a with pos | neg
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo pos)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi neg)

private theorem maxInterval {a l x h : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    a*x ≤ max (a*l) (a*h) := by
  rcases le_total 0 a with pos | neg
  · exact (mul_le_mul_of_nonneg_left hi pos).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left lo neg).trans (le_max_left _ _)

private theorem tickWeight (s : ℕ) (hs : 2 ≤ s) : (markNat s : ℝ)/1000000 = w s := by
  by_cases h : s < 8
  · interval_cases s <;> norm_num [markNat,w]
  · rw [wTail s (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ s by omega)
    rw [Nat.add_comm]
    norm_num [markNat]

private noncomputable def realHead (b : Box) (v : Witness) : ℝ :=
  let a := (v.alpha:ℝ)/100000000
  let d := (v.beta:ℝ)/100000000
  0.0725 + min (a*(b.rl:ℝ)) (a*(b.rh:ℝ)) + min (d*(b.cl:ℝ)) (d*(b.ch:ℝ))

private theorem castHead (b : Box) (v : Witness) : (Cap77LowZeroChart.head b v:ℝ) = realHead b v := by
  unfold Cap77LowZeroChart.head realHead
  push_cast
  rfl

private noncomputable def realPrice (b : Box) (v : Witness) (k : ℕ) : ℝ :=
  let s : ℕ := k+2
  let x : ℝ := 1/(s:ℝ)
  let y : ℝ := (markNat s:ℝ)*x/1000000
  let a := (v.alpha:ℝ)/100000000
  let d := (v.beta:ℝ)/100000000
  let e := rowTicks[k]!
  y*(0.0057+0.001237*((b.rl:ℝ)-x)+0.000004*(((b.rl:ℝ)-x)^2-(b.rh:ℝ)/2+x^2)) - a*x -
    max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale)

private theorem castPrice (b : Box) (v : Witness) (k : ℕ) : (Cap77LowZeroChart.rowPrice b v k:ℝ) = realPrice b v k := by
  unfold Cap77LowZeroChart.rowPrice realPrice
  push_cast
  rfl

variable {I : Type*} [DecidableEq I]

private theorem leafPrice (U : Finset I) (s : I → ℕ) (cap : U.card ≤ 75)
    (width : ∀ i ∈ U, 2 ≤ s i ∧ s i ≤ 40) {b : Box} {v : Witness}
    (inside : Inside b (∑ i ∈ U, 1/(s i:ℝ)) (widthCost U s))
    (left : (1:ℚ)/2 ≤ b.rl) (dummy : upper v ≤ Cap77LowZeroChart.head b v)
    (paid : ∀ k : ℕ, k < 39 → upper v ≤ Cap77LowZeroChart.head b v+75*Cap77LowZeroChart.rowPrice b v k) :
    (upper v:ℝ) ≤ Cap77NarrowBudget.price U s 0.0725 0.0057 := by
  let x (i : I) : ℝ := 1/(s i:ℝ)
  let y (i : I) : ℝ := w (s i)/(s i:ℝ)
  let c (i : I) : ℝ := (s i:ℝ)*Cap79Mean.logCost (s i)
  let a : ℝ := (v.alpha:ℝ)/100000000
  let d : ℝ := (v.beta:ℝ)/100000000
  let base : ℝ := ((upper v:ℝ)-realHead b v)/75
  let fee (i : I) := y i*(0.0057+0.001237*((b.rl:ℝ)-x i)+0.000004*(((b.rl:ℝ)-x i)^2-(b.rh:ℝ)/2+(x i)^2))
  have dummy' : (upper v:ℝ) ≤ realHead b v := by
    rw [←castHead]; exact_mod_cast dummy
  have baseNonpos : base ≤ 0 := by dsimp only [base]; linarith only [dummy']
  have rowPlane (i : I) (hi : i ∈ U) : a*x i+d*c i+base ≤ fee i := by
    let k := s i - 2
    obtain ⟨slo,shi⟩ := width i hi
    have eqk : k+2 = s i := by dsimp [k]; omega
    have small : k < 39 := by dsimp [k]; omega
    let e := rowTicks[k]!
    have h : (upper v:ℝ) ≤ realHead b v+75*realPrice b v k := by
      rw [←castHead,←castPrice]; exact_mod_cast (paid k small)
    have logs := Cap77WidthChart.rowLogs small
    dsimp only at logs
    rw [eqk] at logs
    have co : d*c i ≤ max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale) := by
      simpa only [c,Cap79Mean.logCost,mul_div_assoc] using (maxInterval (a:=d) logs.1 logs.2.1)
    have wy : (markNat (s i):ℝ)*x i/1000000 = y i := by
      rw [show (markNat (s i):ℝ)*x i/1000000 = (markNat (s i):ℝ)/1000000*x i by ring,
        tickWeight (s i) slo]
      dsimp [x,y]
      ring
    dsimp only [realPrice] at h
    rw [eqk] at h
    change (upper v:ℝ) ≤ realHead b v+75*(
      (markNat (s i):ℝ)*x i/1000000*(0.0057+0.001237*((b.rl:ℝ)-x i)+0.000004*(((b.rl:ℝ)-x i)^2-(b.rh:ℝ)/2+(x i)^2)) - a*x i -
      max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale)) at h
    rw [wy] at h
    change (upper v:ℝ) ≤ realHead b v+75*(fee i - a*x i -
      max (d*(e.logCostLo:ℝ)/scale) (d*(e.logCostHi:ℝ)/scale)) at h
    dsimp only [base]
    linarith only [h,co]
  have combined := widthPlane U x c fee a d base rowPlane
  have basePad : 75*base ≤ (U.card:ℝ)*base := mul_le_mul_of_nonpos_right (by exact_mod_cast cap) baseNonpos
  obtain ⟨rlo,rhi,clo,chi⟩ := inside
  have ma : min (a*(b.rl:ℝ)) (a*(b.rh:ℝ)) ≤ a*(∑ i ∈ U, x i) := minInterval rlo rhi
  have md : min (d*(b.cl:ℝ)) (d*(b.ch:ℝ)) ≤ d*(∑ i ∈ U, c i) := minInterval clo chi
  have slice : (upper v:ℝ) ≤ 0.0725+(∑ i ∈ U, fee i) := by
    dsimp only [base] at combined basePad
    dsimp only [realHead] at combined basePad
    change min (a*(b.rl:ℝ)) (a*(b.rh:ℝ)) ≤ a*(∑ i ∈ U, x i) at ma
    change min (d*(b.cl:ℝ)) (d*(b.ch:ℝ)) ≤ d*(∑ i ∈ U, c i) at md
    linarith only [combined,basePad,ma,md]
  have leftCast : ((1/2:ℚ):ℝ) ≤ (b.rl:ℝ) := by exact_mod_cast left
  have leftR : (1:ℝ)/2 ≤ b.rl := by norm_num at leftCast ⊢; exact leftCast
  have limits (i) (hi : i ∈ U) : 0 ≤ x i ∧ x i ≤ 1/2 ∧ x i ≤ (b.rl:ℝ) := by
    have s2 : (2:ℝ) ≤ s i := by exact_mod_cast (width i hi).1
    have bound : x i ≤ 1/2 := by dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) s2
    exact ⟨by dsimp [x]; positivity, bound,bound.trans leftR⟩
  have mark (i) (_ : i ∈ U) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have floor := localFloor U x y limits mark rlo rhi 0.0057
  obtain ⟨pair,triple⟩ := orderedIdentities U s
  change PairStar.pairs U w s = ∑ i ∈ U, y i*((∑ j ∈ U, x j)-x i) at pair
  change TripleStar.triples U w s = ∑ i ∈ U, y i*(((∑ j ∈ U, x j)-x i)^2-(∑ j ∈ U, (x j)^2)+(x i)^2) at triple
  rw [←pair,←triple] at floor
  change (∑ i ∈ U, fee i) ≤ 0.0057*(∑ i ∈ U, y i)+0.001237*PairStar.pairs U w s+
    0.000004*TripleStar.triples U w s at floor
  unfold Cap77NarrowBudget.price
  change (upper v:ℝ) ≤ 0.0725+0.0057*(∑ i ∈ U, y i)+0.001237*PairStar.pairs U w s+0.000004*TripleStar.triples U w s
  linarith only [slice,floor]

omit [DecidableEq I] in
private theorem coordinates (U : Finset I) (s : I → ℕ) (least : 33 ≤ U.card) (cap : U.card ≤ 75)
    (widths : ∀ i ∈ U, 2 ≤ s i ∧ s i ≤ 40) :
    Inside Cap77LowZeroChart.initial (∑ i ∈ U, 1/(s i:ℝ)) (widthCost U s) := by
  have lo (i) (hi : i ∈ U) : (1/40:ℝ) ≤ 1/(s i:ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (widths i hi).1))
      (by exact_mod_cast (widths i hi).2)
  have hi (i) (mem : i ∈ U) : 1/(s i:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (widths i mem).1)
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  have c := sum_le_sum (s:=U) fun i mem => (costRange (s i) (widths i mem).1).1
  have d := sum_le_sum (s:=U) fun i mem => (costRange (s i) (widths i mem).1).2
  have least' : (33:ℝ) ≤ U.card := by exact_mod_cast least
  have cap' : (U.card:ℝ) ≤ 75 := by exact_mod_cast cap
  simp only [sum_const,nsmul_eq_mul] at l h c d
  simp only [Inside,Cap77LowZeroChart.initial,Rat.cast_div,Rat.cast_ofNat,widthCost]
  exact ⟨by linarith only [l,least'],by linarith only [h,cap'],by linarith only [c,least'],by linarith only [d,cap']⟩

open PairStar TripleStar in
private theorem costNonneg (U : Finset I) (s : I → ℕ) : 0 ≤ Cap77NarrowBudget.price U s 0.0725 0.0057 := by
  have p : 0 ≤ pairs U w s := by
    rw [pairs_eq_nested]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg (div_nonneg (wNonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have t : 0 ≤ triples U w s := by
    unfold triples
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      div_nonneg (div_nonneg (div_nonneg (wNonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have u : 0 ≤ ∑ i ∈ U, w (s i)/(s i:ℝ) := sum_nonneg fun i _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  unfold Cap77NarrowBudget.price Cap77NarrowBudget.first
  linarith only [p,t,u]

/-- Small stars cannot have a positive mark, with any lists or incidences. -/
theorem rawSmall (U : Finset I) (small : U.card ≤ 32) (L : I → Finset (Fin 40)) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  have zero (f : U → Fin 40) : w (missCount f) = 0 := by
    apply wTail
    have h := card_image_le (s := (univ : Finset U)) (f := f)
    rw [card_univ,Fintype.card_coe] at h
    unfold missCount
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  unfold Cap77RebalancedGraph.Pays
  simp only [zero,sum_const_zero]
  exact mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (costNonneg U _)

/-- Complete original low-degree price when every list has width at least two. -/
theorem rawWide (U : Finset I) (cap : U.card ≤ 75) (L : I → Finset (Fin 40))
    (wide : ∀ i ∈ U, 2 ≤ (L i).card) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  by_cases low : U.card ≤ 32
  · exact rawSmall U low L
  let s := fun i => (L i).card
  have valid (i) (mem : i ∈ U) : 2 ≤ s i ∧ s i ≤ 40 :=
    ⟨wide i mem, by simpa [s] using card_le_card (subset_univ (L i))⟩
  have least : 33 ≤ U.card := by omega
  have used : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,v,inside,good⟩ := lowCover Cap77LowZeroChart.certificate Cap77LowZeroChart.initial
    (coordinates U s least cap valid) Cap77LowZeroChart.certified
  obtain ⟨range,poly,tick,bern,left,dummy,paid⟩ := leafFacts good
  have nonneg : 0 ≤ widthCost U s := by
    exact sum_nonneg fun i hi => (by linarith only [(costRange (s i) (wide i hi)).1])
  have bound := Cap77ZeroChart.leafProbability b v (widthCost U s) nonneg inside.2.2.2 poly tick
  rw [←rootProduct_eq_exp U s wide] at bound
  have pn : (0:ℝ) ≤ (prob v:ℝ) := by exact_mod_cast (show 0 ≤ prob v by unfold prob; positivity)
  have lower : (39:ℝ)*prob v ≤ starMean U L := by linarith only [bound,geometricMeanLower U L wide]
  have mark := trueMarkAt U L used (fun i hi => by have h := wide i hi; omega) (prob v:ℝ) pn lower
  have castBern : (Cap77WidthChart.bernstein v:ℝ) ≤ (upper v:ℝ) := by exact_mod_cast bern
  rw [Cap77WidthMeasure.bernstein_eq_of_prob v range] at castBern
  exact mark.trans (mul_le_mul_of_nonneg_left (castBern.trans (leafPrice U s cap valid inside left dummy paid))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _))

/-- Empty fibres have zero raw mass, so the complete no-singleton sector is covered. -/
theorem rawNoSingletons (U : Finset I) (cap : U.card ≤ 75) (L : I → Finset (Fin 40))
    (none : ∀ i ∈ U, (L i).card ≠ 1) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  by_cases pos : ∀ i ∈ U, 0 < (L i).card
  · exact rawWide U cap L fun i hi => by have h₁ := pos i hi; have h₂ := none i hi; omega
  · exact Cap77RebalancedGraph.emptyPays U L _ pos

/-- Only positive singleton sectors above degree 32 remain as local premises. -/
theorem cap77OfSingletonSectors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : ∀ (U : Finset V), 33 ≤ U.card → U.card ≤ 75 → ∀ L : V → Finset (Fin 40),
      (∀ i ∈ U, 0 < (L i).card) → (∃ i ∈ U, (L i).card = 1) →
        Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057))
    (top : Cap77ZeroChart.SingletonLaw V) : G.Colorable 40 := by
  apply Cap77ZeroChart.cap77OfLowAndSingleton G tri cap _ top
  intro U capU L pos
  by_cases d : U.card ≤ 32
  · exact rawSmall U d L
  by_cases occurs : ∃ i ∈ U, (L i).card = 1
  · exact low U (by omega) capU L pos occurs
  · exact rawNoSingletons U capU L (fun i hi h => occurs ⟨i,hi,h⟩)

end TriangleFreeTransition.Cap77LowZero
