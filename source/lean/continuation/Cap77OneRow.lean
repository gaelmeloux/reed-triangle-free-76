import Cap77RowBalance
import Cap79Prefix
import SingletonVariance
import UpperCount
import MarkedStarGraph

namespace TriangleFreeTransition.Cap77OneRow

open Finset Polynomial UpperBinomial
open scoped Polynomial

private noncomputable def factor (a : ℝ) : ℝ[X] := C (1-a) + C a * X
private noncomputable def pgf (l : List ℝ) : ℝ[X] := (l.map factor).prod
private noncomputable def readout (F : ℕ → ℝ) (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun n => F (k+n) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

private theorem readMonomial (F : ℕ → ℝ) (k n : ℕ) (a : ℝ) :
    readout F k (monomial n a) = a * F (k+n) := by
  simp [readout,Polynomial.lsum_apply,Polynomial.sum_monomial_index,mul_comm]

private theorem readShift (F : ℕ → ℝ) (k : ℕ) (p : ℝ[X]) :
    readout F k (X*p) = readout F (k+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial n r => simp [Polynomial.X_mul_monomial,readMonomial,Nat.add_assoc,Nat.add_comm 1 n]

private theorem readPgf (l : List ℝ) (F : ℕ → ℝ) (k : ℕ) :
    readout F k (pgf l) = bernoulli l F k := by
  induction l generalizing k with
  | nil =>
    change readout F k 1 = F k
    simpa using readMonomial F k 0 1
  | cons a l ih =>
    change readout F k ((C (1-a)+C a*X)*pgf l) = _
    rw [add_mul,mul_assoc,←Polynomial.smul_eq_C_mul,←Polynomial.smul_eq_C_mul,map_add,map_smul,map_smul,
      readShift,ih,ih]
    rfl

private theorem evalPgf (l : List ℝ) (z : ℝ) :
    (pgf l).eval z = (l.map (fun a => 1-a+a*z)).prod := by
  induction l with
  | nil => simp [pgf]
  | cons a l ih =>
    change (factor a * pgf l).eval z = _
    simp [Polynomial.eval_mul,factor,ih]

private theorem scaledFactors {α : Type*} (S : Finset α) (p : α → ℝ) {z : ℝ} (hz : 1-z ≠ 0) :
    (∏ j ∈ S, (1-p j+p j*z)) = (1-z)^S.card * ∏ j ∈ S, (1/(1-z)-p j) := by
  rw [←Finset.prod_const,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  field_simp
  ring

private theorem scaledList (l : List ℝ) {z : ℝ} (hz : 1-z ≠ 0) :
    (l.map (fun a => 1-a+a*z)).prod = (1-z)^l.length * (l.map (fun a => 1/(1-z)-a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,ih]
    have fac : 1-a+a*z = (1-z)*(1/(1-z)-a) := by field_simp; ring
    rw [fac]; ring

/-- Generating function of independent Bernoullis after one uniformly selected
coordinate is discarded. The same compressed parameters serve all test functions. -/
theorem suppressedFactors {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (p : K → ℝ) (bounds : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    ∃ r : List ℝ, r.length = Fintype.card K-1 ∧ (∀ a ∈ r, 0 ≤ a ∧ a ≤ 1) ∧
      ∀ z : ℝ, (∑ i, ∏ j ∈ univ.erase i, (1-p j+p j*z)) =
        (Fintype.card K : ℝ) * (r.map (fun a => 1-a+a*z)).prod := by
  classical
  obtain ⟨r,hr,hb,hx⟩ := Cap77RowBalance.compressedRow p bounds
  refine ⟨r.toList,by simpa using hr,by simpa using hb,fun z => ?_⟩
  by_cases eq : z = 1
  · subst z; simp
  have nz : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm eq)
  simp_rw [scaledFactors _ p nz,card_erase_of_mem (mem_univ _),card_univ]
  rw [←mul_sum,hx,scaledList _ nz]
  simp only [Multiset.length_toList,hr,←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]
  ring

variable {q : ℕ}

/-- Average the pinned Bernoulli laws on the actual row support, retaining every
parameter outside that support. The resulting list has exactly one fewer entry. -/
theorem retainedLaw (S : Finset (Fin q)) (pos : S.Nonempty) (p : Fin q → ℝ)
    (bounds : ∀ c, 0 ≤ p c ∧ p c ≤ 1) :
    ∃ l : List ℝ, l.length = q-1 ∧ (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) ∧
      ∀ F : ℕ → ℝ, (∑ i ∈ S, bernoulli ((List.finRange q).map (Function.update p i 0)) F 0) =
        (S.card:ℝ)*bernoulli l F 0 := by
  classical
  let _ : Nonempty S := pos.to_subtype
  obtain ⟨r,hr,hb,hz⟩ := suppressedFactors (fun i : S => p i) (fun i => bounds i)
  let outside := (univ \ S : Finset (Fin q))
  let out := outside.toList.map p
  refine ⟨out ++ r,?_,?_,?_⟩
  · have count : S.card ≤ q := by simpa using card_le_card (subset_univ S)
    have positive := card_pos.mpr pos
    simp only [List.length_append,Fintype.card_coe] at hr ⊢
    simp [out,outside,Finset.card_sdiff_of_subset (subset_univ S),hr]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with a | b
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp a
      exact bounds c
    · exact hb x b
  · have peq : (∑ i ∈ S,pgf ((List.finRange q).map (Function.update p i 0))) =
        (S.card:ℝ) • pgf (out++r) := by
      apply Polynomial.funext
      intro z
      simp only [Polynomial.eval_finsetSum,Polynomial.eval_smul,smul_eq_mul,evalPgf]
      let f (c : Fin q) := 1-p c+p c*z
      have one (i : S) : (((List.finRange q).map (Function.update p i.val 0)).map
          (fun a => 1-a+a*z)).prod = (∏ c ∈ outside, f c)*(∏ j ∈ univ.erase i, f j.val) := by
        let g (c : Fin q) := 1-Function.update p i.val 0 c+Function.update p i.val 0 c*z
        rw [List.map_map]
        change ((List.finRange q).map g).prod = _
        rw [←List.prod_toFinset _ (List.nodup_finRange q),List.toFinset_finRange]
        have dis : Disjoint outside S := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
        have joint : outside ∪ S = univ := by ext c; simp [outside]
        rw [←joint,prod_union dis]
        congr 1
        · apply prod_congr rfl; intro c hc
          have ne : c ≠ i.val := fun e => (mem_sdiff.mp hc).2 (e ▸ i.property)
          simp [f,ne]
        · rw [←Finset.prod_coe_sort]
          have erased := Finset.prod_erase_mul (univ : Finset S) (fun c => g c.val) (mem_univ i)
          have gi : g i.val = 1 := by simp [g]
          rw [gi,mul_one] at erased
          rw [←erased]
          apply prod_congr rfl
          intro j hj
          have ne : j.val ≠ i.val := fun e => (mem_erase.mp hj).1 (Subtype.ext e)
          simp [g,f,ne]
      rw [←Finset.sum_coe_sort]
      simp_rw [one]
      rw [←mul_sum,hz]
      have outsideProd : (out.map (fun a => 1-a+a*z)).prod = ∏ c ∈ outside, f c := by
        change ((outside.toList.map p).map _).prod = _
        simp [List.map_map,f,Function.comp_def]
      simp only [List.map_append,List.prod_append,outsideProd,Fintype.card_coe]
      ring
    intro F
    have e := congrArg (fun t => readout F 0 t) peq
    simpa only [map_sum,map_smul,smul_eq_mul,readPgf] using e


variable {I : Type*} [DecidableEq I]

private theorem pinPartition (U : Finset I) (L : I → Finset (Fin q)) {i : I} (hi : i ∈ U)
    (F : ℕ → ℝ) : (∑ h ∈ starChoices U L, F (missCount h)) =
      ∑ y ∈ L i, ∑ h ∈ starChoices U (Function.update L i {y}), F (missCount h) := by
  classical
  let k : U := ⟨i,hi⟩
  have pin (y : Fin q) (hy : y ∈ L i) : starChoices U (Function.update L i {y}) =
      (starChoices U L).filter (fun h => h k = y) := by
    ext h
    simp only [starChoices,Finset.mem_filter,Fintype.mem_piFinset]
    constructor
    · intro allowed
      have atI : h k = y := by simpa [k] using allowed k
      refine ⟨fun j => ?_,atI⟩
      by_cases eq : j.val = i
      · have same : j = k := Subtype.ext eq
        subst j; exact atI ▸ hy
      · simpa [Function.update_of_ne eq] using allowed j
    · rintro ⟨allowed, atI⟩ j
      by_cases eq : j.val = i
      · have same : j = k := Subtype.ext eq
        subst j; simpa [k] using atI
      · simpa [Function.update_of_ne eq] using allowed j
  rw [←Finset.sum_fiberwise_of_maps_to (g := fun h : U → Fin q => h k)
    (t := L i) (s := starChoices U L) (fun h hh => Fintype.mem_piFinset.mp hh k) (fun h => F (missCount h))]
  exact sum_congr rfl fun y hy => by rw [pin y hy]

/-- Actual categorical row fillings, grouped by the selected row's value, are
convex dominated by a single list of `q-1` independent Bernoulli parameters. -/
theorem actualDominatingLaw (U : Finset I) (L : I → Finset (Fin q)) {i : I} (hi : i ∈ U)
    (pos : (L i).Nonempty) : ∃ l : List ℝ, l.length = q-1 ∧ (∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) ∧
      ∀ F : ℕ → ℝ, Monotone (fun k => F (k+1)-F k) →
        (∑ h ∈ starChoices U L, F (missCount h)) ≤ (starChoices U L).card * bernoulli l F 0 := by
  classical
  let V := U.erase i
  let p (c : Fin q) := ∏ j ∈ V, avoidCoupon (L j) c
  let m := ∏ j ∈ V, ((L j).card : ℝ)
  have interval (c : Fin q) : 0 ≤ p c ∧ p c ≤ 1 := by
    have hr (j : I) : 0 ≤ avoidCoupon (L j) c ∧ avoidCoupon (L j) c ≤ 1 :=
      ⟨by unfold avoidCoupon; positivity, by unfold avoidCoupon; apply div_le_one_of_le₀
        <;> first | exact_mod_cast card_le_card (erase_subset c (L j)) | positivity⟩
    exact ⟨prod_nonneg (fun j _ => (hr j).1),prod_le_one₀ (fun j _ => (hr j).1) (fun j _ => (hr j).2)⟩
  obtain ⟨l, len, range, law⟩ := retainedLaw (L i) pos p interval
  refine ⟨l,len,range,fun F conv => ?_⟩
  have pinned (y : Fin q) : (∑ h ∈ starChoices U (Function.update L i {y}), F (missCount h)) ≤
      m * bernoulli ((List.finRange q).map (Function.update p y 0)) F 0 := by
    let Q := Function.update L i {y}
    have same (j : I) (h : j ∈ V) : Q j = L j := Function.update_of_ne (mem_erase.mp h).1 ..
    have point : Q i = {y} := Function.update_self ..
    have weight : (∏ j ∈ U, ((Q j).card : ℝ)) = m := by
      rw [←prod_erase_mul U _ hi,point,card_singleton,Nat.cast_one,mul_one]
      exact prod_congr rfl fun j hj => by rw [same j hj]
    have marg : (fun c => ∏ j ∈ U, avoidCoupon (Q j) c) = Function.update p y 0 := by
      funext c
      rw [←prod_erase_mul U _ hi,point]
      have pr : (∏ j ∈ U.erase i, avoidCoupon (Q j) c) = p c :=
        prod_congr rfl fun j hj => by rw [same j hj]
      rw [pr]
      by_cases cy : c = y <;> simp [cy,avoidCoupon]
    simpa only [weight,marg] using starIndependent U Q F conv
  have mass : m*(L i).card = (starChoices U L).card := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun j => (L j).card),Nat.cast_prod]
    exact prod_erase_mul U (fun j => ((L j).card:ℝ)) hi
  rw [pinPartition U L hi F]
  calc
    _ ≤ ∑ y ∈ L i, m * bernoulli ((List.finRange q).map (Function.update p y 0)) F 0 :=
      sum_le_sum fun y _ => pinned y
    _ = _ := by rw [←mul_sum,law,←mul_assoc,mass]

private theorem affineBern (l : List ℝ) (d : ℝ) (k : ℕ) :
    bernoulli l (fun n => d*(n:ℝ)) k = d*((k:ℝ)+l.sum) := by
  induction l generalizing k with
  | nil => simp [UpperBinomial.bernoulli]
  | cons a l ih => simp only [UpperBinomial.bernoulli,ih,List.sum_cons,Nat.cast_add,Nat.cast_one]; ring

/-- One-row compression at the exact mean for arbitrary positive lists, arbitrary
incidences and any discretely convex payoff. -/
theorem oneRowBinomial (hq : 2 ≤ q) (U : Finset I) (L : I → Finset (Fin q))
    (nonempty : U.Nonempty) (pos : ∀ j ∈ U, 0 < (L j).card)
    (F : ℕ → ℝ) (conv : Monotone (fun k => F (k+1)-F k)) :
    (∑ h ∈ starChoices U L, F (missCount h)) ≤ (starChoices U L).card *
      Cap79Prefix.binomial (q-1) (starMean U L/((q-1:ℕ):ℝ)) F := by
  classical
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨l,len,bounds,dom⟩ := actualDominatingLaw U L hi (card_pos.mp (pos i hi))
  have mass : 0 < ((starChoices U L).card : ℝ) := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun j => (L j).card)]
    exact_mod_cast prod_pos pos
  have compare (d : ℝ) : d*starMean U L ≤ d*l.sum := by
    have cv : Monotone (fun k : ℕ => d*((k+1:ℕ):ℝ)-d*(k:ℝ)) := by
      intro j k _; push_cast; ring_nf; exact le_rfl
    have bound := dom (fun n => d*(n:ℝ)) cv
    rw [←mul_sum,affineBern,Nat.cast_zero,zero_add,sumMissCount U L pos] at bound
    exact (le_of_mul_le_mul_left (by convert bound using 1; ring) mass)
  have mean : l.sum = starMean U L := by have a := compare 1; have b := compare (-1); linarith
  have listRange (r : List ℝ) (hr : ∀ a ∈ r, 0 ≤ a ∧ a ≤ 1) : 0 ≤ r.sum ∧ r.sum ≤ r.length := by
    induction r with
    | nil => simp
    | cons a r ih =>
      have head := hr a (by simp)
      have tail := ih (fun x hx => hr x (by simp [hx]))
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]; constructor <;> linarith
  have hb := listRange l bounds
  rw [mean,len] at hb
  have count : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-1)
  let mu := starMean U L/((q-1:ℕ):ℝ)
  have z : 0 ≤ mu := div_nonneg hb.1 count.le
  have o : mu ≤ 1 := (div_le_one count).2 hb.2
  have s : l.sum = (l.length:ℝ)*mu := by rw [mean,len]; exact (mul_div_cancel₀ _ count.ne').symm
  have sm := bernoulli_le_binomial l F mu conv (fun x hx => (bounds x hx).1)
    (fun x hx => (bounds x hx).2) z o s
  rw [len] at sm
  exact (dom F conv).trans (mul_le_mul_of_nonneg_left sm mass.le)

/-- The true 40-colour mark uses its established convex majorant only on the right. -/
theorem trueMark (U : Finset I) (L : I → Finset (Fin 40)) (nonempty : U.Nonempty)
    (pos : ∀ j ∈ U, 0 < (L j).card) :
    (∑ h ∈ starChoices U L, UpperCount.w (missCount h)) ≤ (starChoices U L).card *
      Cap79Prefix.binomial 39 (starMean U L/39) UpperCount.phi :=
  (sum_le_sum fun g _ => UpperCount.wLePhi (missCount g)).trans
    (by simpa using oneRowBinomial (by decide : 2 ≤ 40) U L nonempty pos UpperCount.phi UpperCount.phiConvex)


/-- Empty-list exterior fibres contribute exactly zero at both sides. -/
theorem allFibreMark (U : Finset I) (L : I → Finset (Fin 40)) (nonempty : U.Nonempty) :
    (∑ h ∈ starChoices U L, UpperCount.w (missCount h)) ≤ (starChoices U L).card *
      Cap79Prefix.binomial 39 (starMean U L/39) UpperCount.phi := by
  classical
  by_cases pos : ∀ j ∈ U, 0 < (L j).card
  · exact trueMark U L nonempty pos
  push Not at pos
  obtain ⟨j,hj,empty⟩ := pos
  have le : L j = ∅ := card_eq_zero.mp (by omega)
  have none : starChoices U L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro h hh
    have hit := Fintype.mem_piFinset.mp hh (⟨j,hj⟩ : U)
    change h ⟨j,hj⟩ ∈ L j at hit
    simp [le] at hit
  simp [none]

/-- Sum the true mark under uniform graph colourings with the exact filling
multiplicity of each exterior fibre. The independent neighbourhood is nonempty. -/
theorem graphMark {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R U : Finset V) (v : V) (nonempty : U.Nonempty) (apart : Disjoint R U)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (nbr : ∀ x, x ∈ U ↔ x ∈ R ∪ U ∧ G.Adj v x) :
    (∑ h ∈ states (C := Fin 40) G (R ∪ U), UpperCount.w (available G (R ∪ U) h v).card) ≤
      ∑ f ∈ states (C := Fin 40) G R, (starChoices U (available G R f)).card *
        Cap79Prefix.binomial 39 (starMean U (available G R f)/39) UpperCount.phi := by
  rw [rootObservable G R U v apart ind nbr UpperCount.w]
  exact sum_le_sum fun f _ => allFibreMark U (available G R f) nonempty

/-- Three identical full four-colour rows refute counting two overlapping selected
rows as two lost degrees. The convex decreasing hinge has total 24 on 64 draws. -/
theorem overlappingRows :
    (∑ h : Fin 3 → Fin 4, missCount h) = 108 ∧
    (∑ h : Fin 3 → Fin 4, (2-missCount h)) = 24 ∧
    Cap79Prefix.binomial 2 (27/32) (fun n => ((2-n : ℕ):ℝ)) = 5/16 ∧
    (5/16:ℝ) < 24/64 := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · decide +kernel
  · decide +kernel
  · norm_num [Cap79Prefix.binomial,Finset.sum_range_succ,Nat.choose]

end TriangleFreeTransition.Cap77OneRow
