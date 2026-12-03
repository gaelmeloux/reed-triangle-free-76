import Cap81TripleStar
import UpperCount

namespace TriangleFreeTransition.Cap77NarrowBudget
open Finset PositiveMark PairStar TripleStar UpperCount
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def first (U : Finset V) (s : V → ℕ) : ℝ := ∑ i ∈ U, w (s i)/(s i : ℝ)

noncomputable def price (U : Finset V) (s : V → ℕ) (b a : ℝ) : ℝ :=
  b+a*first U s+0.001237*pairs U w s+0.000004*triples U w s

omit [Fintype V] in
private theorem priceCongr (U : Finset V) {s t : V → ℕ} (eq : ∀ i ∈ U, s i = t i) (b a : ℝ) :
    price U s b a = price U t b a := by
  have one : first U s = first U t := sum_congr rfl (fun i hi => by rw [eq i hi])
  have two : pairs U w s = pairs U w t := by
    unfold pairs
    apply sum_congr rfl
    rintro ⟨i,j⟩ ij
    rw [eq i (mem_offDiag.mp ij).1,eq j (mem_offDiag.mp ij).2.1]
  have three : triples U w s = triples U w t := by
    unfold triples
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => sum_congr rfl (fun k hk => ?_)))
    rw [eq i hi,eq j (mem_of_mem_erase hj),eq k (mem_of_mem_erase (mem_of_mem_erase hk))]
  simp only [price,one,two,three]

/-- The first marked deletion bounds all reciprocal-weighted singleton and wider rows. -/
theorem firstBudget (G : SimpleGraph V) (H U : Finset V) (sub : U ⊆ H)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (budget : DeletionBudget G (Fin 40) H U 4.1 w 0.15635) :
    (∑ f ∈ states (C:=Fin 40) G H, first U (fun i => (available G H f i).card)) ≤
      (number G (Fin 40) H : ℝ) * U.card * (1/4.1) * 0.15635 := by
  classical
  unfold first
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ U, (0.15635:ℝ)*((1/4.1)*number G (Fin 40) H) := by
      apply sum_le_sum
      intro i hi
      have incl : ({i} : Finset V) ⊆ U := singleton_subset_iff.mpr hi
      obtain ⟨ratio,marked⟩ := budget {i} incl
      have kept := retainMark G (Fin 40) H {i} {i} (incl.trans sub) (by rfl)
        (fun v hv u hu => ind v (incl hv) u (incl hu)) i (by simp) w wNonneg wLeOne
      have main := kept.trans ((marked i (by simp)).trans (mul_le_mul_of_nonneg_left ratio (by norm_num)))
      simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using main
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

noncomputable def cost (d : ℕ) (b a : ℝ) : ℝ := b+a*d*(1/4.1)*0.15635 +
  0.001237*(d*(d-1):ℕ)*(1/4.1)^2*0.15635 +
  0.000004*(d*(d-1)*(d-2):ℕ)*(1/4.1)^3*0.15635

/-- Exact extension-weighted graph cost for any constant and nonnegative first-order mark price. -/
theorem graphPrice (G : SimpleGraph V) (R U : Finset V) (v : V) (apart : Disjoint R U)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) (nbr : ∀ i, i ∈ U ↔ i ∈ R ∪ U ∧ G.Adj v i)
    (d : ℕ) (hd : U.card ≤ d) (b a : ℝ) (ha : 0 ≤ a)
    (budget : DeletionBudget G (Fin 40) (R ∪ U) U 4.1 w 0.15635)
    (extra : (V → Fin 40) → ℝ)
    (localPay : ∀ f ∈ states (C:=Fin 40) G R,
      (∑ g ∈ starChoices U (available G R f), w (missCount g)) ≤
        (∏ i ∈ U, ((available G R f i).card : ℝ))*(price U (fun i => (available G R f i).card) b a + extra f)) :
    exteriorMoment G (Fin 40) (R ∪ U) v w ≤ (number G (Fin 40) (R ∪ U) : ℝ)*cost d b a +
      ∑ f ∈ states (C:=Fin 40) G R, (∏ i ∈ U, ((available G R f i).card : ℝ))*extra f := by
  classical
  let H := R ∪ U
  let Z : ℝ := number G (Fin 40) H
  let s (Y : Finset V) (f : V → Fin 40) (i : V) := (available G Y f i).card
  have stable (f : V → Fin 40) : price U (s H f) b a = price U (s R (restrictState R f)) b a :=
    priceCongr U (fun i hi => congrArg Finset.card (independentAvailable G R U i hi ind f)) _ _
  have eq := independentObservable G R U apart ind (fun f (_ : U → Fin 40) => price U (s R f) b a)
  simp_rw [←stable] at eq
  simp only [sum_const,card_starChoices,nsmul_eq_mul,Nat.cast_prod] at eq
  have ext : exteriorMoment G (Fin 40) H v w ≤ (∑ f ∈ states (C:=Fin 40) G H, price U (s H f) b a) +
      ∑ f ∈ states (C:=Fin 40) G R, (∏ i ∈ U, ((available G R f i).card : ℝ))*extra f := by
    unfold exteriorMoment
    rw [rootObservable G R U v apart ind nbr w,eq,←sum_add_distrib]
    exact sum_le_sum (fun f hf => by simpa only [s,mul_add] using localPay f hf)
  have sub : U ⊆ H := subset_union_right
  have z0 : 0 ≤ Z := Nat.cast_nonneg _
  have o := firstBudget G H U sub ind budget
  have p := pairsBudget (C:=Fin 40) G H U sub ind w wNonneg wLeOne (by norm_num) budget
  have t := triplesBudget (C:=Fin 40) G H U sub ind w wNonneg wLeOne (by norm_num) budget
  have d2 : U.offDiag.card ≤ d*(d-1) := by
    rw [offDiag_card,←Nat.mul_sub_one]; exact Nat.mul_le_mul hd (by omega)
  have d3 : U.card*(U.card-1)*(U.card-2) ≤ d*(d-1)*(d-2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd (by omega)) (by omega)
  have up1 : Z*(U.card : ℝ) ≤ Z*(d : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) z0
  have up2 : Z*(U.offDiag.card : ℝ) ≤ Z*((d*(d-1):ℕ):ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast d2) z0
  have up3 : Z*((U.card*(U.card-1)*(U.card-2):ℕ):ℝ) ≤ Z*((d*(d-1)*(d-2):ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast d3) z0
  have one := o.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up1 (by norm_num : 0 ≤ (1/4.1:ℝ))) (by norm_num))
  have two := p.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up2 (by norm_num : 0 ≤ (1/4.1:ℝ)^2)) (by norm_num))
  have three := t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up3 (by norm_num : 0 ≤ (1/4.1:ℝ)^3)) (by norm_num))
  have paid : (∑ f ∈ states (C:=Fin 40) G H, price U (s H f) b a) ≤ Z*cost d b a := by
    simp only [price,s,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    change Z*b + _ + _ + _ ≤ _
    unfold cost
    nlinarith only [mul_le_mul_of_nonneg_left one ha,two,three]
  exact ext.trans (add_le_add_left paid _)

theorem degreeCosts : cost 75 0.0725 0.0057 < 0.15635 ∧
    cost 76 0.0645 0.00757 + 1/2000 < 0.15635 := by norm_num [cost]

end TriangleFreeTransition.Cap77NarrowBudget
