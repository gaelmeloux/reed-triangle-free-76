import Cap77Product

namespace TriangleFreeTransition.Cap77ProductGraph
open Finset UpperCount PairStar TripleStar PositiveMark

noncomputable def price {V : Type*} [DecidableEq V] (U : Finset V) (s : V → ℕ) : ℝ :=
  0.0845 + 0.001237*pairs U w s + 0.000004*triples U w s +
  (∏ i ∈ U, (1+2/(s i:ℝ)))/(2000*(61/41)^76)

private theorem priceCongr {V : Type*} [DecidableEq V] (U : Finset V) {s t : V → ℕ}
    (eq : ∀ i ∈ U, s i = t i) : price U s = price U t := by
  have p : pairs U w s = pairs U w t := by
    unfold pairs
    refine sum_congr rfl (fun ij h => ?_)
    rw [eq _ (mem_offDiag.mp h).1,eq _ (mem_offDiag.mp h).2.1]
  have k : triples U w s = triples U w t := by
    unfold triples
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => sum_congr rfl (fun a ha => ?_)))
    rw [eq i hi,eq j (mem_of_mem_erase hj),eq a (mem_of_mem_erase (mem_of_mem_erase ha))]
  have b : (∏ i ∈ U, (1+2/(s i:ℝ))) = ∏ i ∈ U, (1+2/(t i:ℝ)) :=
    prod_congr rfl (fun i hi => by rw [eq i hi])
  simp only [price,p,k,b]

/-- Each actual exterior word carries its full number of neighbour fillings. The remaining
error can be signed and may depend on the entire exterior colouring. -/
theorem weightedMark {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R U : Finset V) (v : V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i) (d : U.card ≤ 76)
    (budget : DeletionBudget G (Fin 40) (R ∪ U) U 4.1 w 0.15635)
    (extra : (V → Fin 40) → ℝ)
    (localPay : ∀ f ∈ states (C:=Fin 40) G R,
      (∑ g ∈ starChoices U (available G R f), w (missCount g)) ≤
        (∏ i ∈ U, ((available G R f i).card:ℝ)) *
          (price U (fun i => (available G R f i).card) + extra f)) :
    exteriorMoment G (Fin 40) (R ∪ U) v w ≤
      (number G (Fin 40) (R ∪ U):ℝ) * (21214983803/137842000000 + 1/2000) +
      ∑ f ∈ states (C:=Fin 40) G R, (∏ i ∈ U, ((available G R f i).card:ℝ)) * extra f := by
  classical
  let H := R ∪ U
  let M (f : V → Fin 40) := ∏ i ∈ U, ((available G R f i).card:ℝ)
  let s (Y : Finset V) (f : V → Fin 40) (i : V) := (available G Y f i).card
  have stable (h : V → Fin 40) : price U (s H h) = price U (s R (restrictState R h)) :=
    priceCongr U (fun i hi => congrArg Finset.card (independentAvailable G R U i hi ind h))
  have eq := independentObservable G R U apart ind (fun f (_ : U → Fin 40) => price U (s R f))
  simp_rw [←stable] at eq
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod] at eq
  have avg : exteriorMoment G (Fin 40) H v w ≤
      (∑ h ∈ states (C:=Fin 40) G H, price U (s H h)) + ∑ f ∈ states G R, M f * extra f := by
    unfold exteriorMoment
    rw [rootObservable G R U v apart ind nbr w,eq,←sum_add_distrib]
    apply sum_le_sum
    intro f hf
    have h := localPay f hf
    simpa only [M,s,mul_add] using h
  let Z : ℝ := number G (Fin 40) H
  have zz : 0 ≤ Z := Nat.cast_nonneg _
  have sub : U ⊆ H := subset_union_right
  have pa := pairsBudget (C:=Fin 40) G H U sub ind w wNonneg wLeOne (by norm_num) budget
  have tr := triplesBudget (C:=Fin 40) G H U sub ind w wNonneg wLeOne (by norm_num) budget
  have pr := Cap77Product.graphProduct G H U sub ind d budget
  have h2 : U.offDiag.card ≤ 76*75 := by
    rw [offDiag_card,← Nat.mul_sub_one]
    exact Nat.mul_le_mul d (by omega)
  have h3 : U.card*(U.card-1)*(U.card-2) ≤ 76*75*74 :=
    Nat.mul_le_mul (Nat.mul_le_mul d (by omega)) (by omega)
  have b2 := mul_le_mul_of_nonneg_left (show (U.offDiag.card:ℝ) ≤ 76*75 by exact_mod_cast h2) zz
  have b3 := mul_le_mul_of_nonneg_left
    (show ((U.card*(U.card-1)*(U.card-2):ℕ):ℝ) ≤ 76*75*74 by exact_mod_cast h3) zz
  have bpr := div_le_div_of_nonneg_right pr (show 0 ≤ (2000:ℝ)*(61/41)^76 by positivity)
  have paid : (∑ h ∈ states (C:=Fin 40) G H, price U (s H h)) ≤
      Z * (21214983803/137842000000 + 1/2000) := by
    simp only [price,s,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_div]
    change Z*0.0845+_+_+_ ≤ _
    change _ ≤ Z*_*(1/4.1)^2*0.15635 at pa
    change _ ≤ Z*_*(1/4.1)^3*0.15635 at tr
    change _ / _ ≤ Z*((61/41)^76)/(2000*(61/41)^76) at bpr
    have pp := pa.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b2 (by norm_num : (0:ℝ) ≤ (1/4.1)^2))
      (by norm_num : (0:ℝ) ≤ 0.15635))
    have tt := tr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b3 (by norm_num : (0:ℝ) ≤ (1/4.1)^3))
      (by norm_num : (0:ℝ) ≤ 0.15635))
    rw [show Z*(61/41)^76 / (2000*(61/41)^76) = Z/2000 by ring] at bpr
    change _ + (∑ h ∈ states G H, ∏ i ∈ U, (1+2/((available G H h i).card:ℝ))) /
        (2000*(61/41)^76) ≤ _
    linarith only [pp,tt,bpr]
  exact avg.trans (add_le_add_left paid _)

end TriangleFreeTransition.Cap77ProductGraph
