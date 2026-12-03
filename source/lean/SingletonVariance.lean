import MarkedChoices

set_option linter.unusedSectionVars false

namespace TriangleFreeTransition
open Finset

noncomputable def starMean {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]
    (U : Finset I) (L : I → Finset C) : ℝ :=
  ∑ c : C, ∏ i ∈ U, (((L i).erase c).card : ℝ) / (L i).card

private noncomputable def missed {J C : Type*} [Fintype J] [DecidableEq C]
    (c : C) (g : J → C) : ℝ := by
  classical exact if ∀ i, g i ≠ c then 1 else 0

private lemma missedSum {J C : Type*} [Fintype J] [Fintype C] [DecidableEq C] (g : J → C) :
    ∑ c : C, missed c g = (missCount g : ℝ) := by
  classical
  have eq : (univ : Finset C) \ univ.image g = univ.filter (fun c => ∀ i, g i ≠ c) := by
    ext c
    simp
  rw [missCount,eq,card_filter]
  push_cast
  simp [missed]

section Choice
variable {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]
    (U : Finset I) (L : I → Finset C)

private lemma avoidCount (A : Finset C) :
    ((starChoices U L).filter (fun g => ∀ i, g i ∉ A)).card = ∏ i ∈ U, ((L i) \ A).card := by
  classical
  have eq : (starChoices U L).filter (fun g => ∀ i, g i ∉ A) =
      Fintype.piFinset (fun i : U => L i \ A) := by
    ext g
    simp only [mem_filter,starChoices,Fintype.mem_piFinset,mem_sdiff]
    exact ⟨fun ⟨hf,hg⟩ i => ⟨hf i,hg i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [eq,Fintype.card_piFinset]
  exact prod_coe_sort U (fun i => (L i \ A).card)

private lemma singleMissSum (c : C) :
    (∑ g ∈ starChoices U L, missed c g) = ∏ i ∈ U, (((L i).erase c).card : ℝ) := by
  classical
  have eq := avoidCount U L {c}
  simp only [mem_singleton,sdiff_singleton_eq_erase] at eq
  rw [card_filter] at eq
  unfold missed
  exact_mod_cast eq

private lemma doubleMissSum (c d : C) :
    (∑ g ∈ starChoices U L, missed c g * missed d g) =
      ∏ i ∈ U, ((((L i).erase c).erase d).card : ℝ) := by
  classical
  have eq := avoidCount U L {c,d}
  have setEq (A : Finset C) : A \ {c,d} = (A.erase c).erase d := by ext; simp; grind
  simp_rw [setEq] at eq
  rw [card_filter] at eq
  have cv : (∑ g ∈ starChoices U L, (if ∀ i, g i ∉ ({c,d} : Finset C) then (1:ℝ) else 0)) =
      ∏ i ∈ U, ((((L i).erase c).erase d).card : ℝ) := by exact_mod_cast eq
  rw [← cv]
  apply sum_congr rfl
  intro g _
  by_cases hc : ∀ i, g i ≠ c <;> by_cases hd : ∀ i, g i ≠ d <;> simp_all [missed]
  grind

private lemma eraseCross (A : Finset C) (c d : C) (hne : c ≠ d) :
    (((A.erase c).erase d).card : ℝ) * A.card ≤ ((A.erase c).card : ℝ) * (A.erase d).card := by
  by_cases hc : c ∈ A <;> by_cases hd : d ∈ A
  · have hed : d ∈ A.erase c := mem_erase.mpr ⟨Ne.symm hne,hd⟩
    have pos := card_pos.mpr ⟨c,hc⟩
    have pos2 := card_pos.mpr ⟨d,hed⟩
    rw [card_erase_of_mem hed, card_erase_of_mem hd, card_erase_of_mem hc]
    rw [card_erase_of_mem hc] at pos2
    push_cast [Nat.cast_sub (by omega : 1 ≤ A.card - 1), Nat.cast_sub (by omega : 1 ≤ A.card)]
    nlinarith
  · have no : d ∉ A.erase c := fun h => hd (mem_of_mem_erase h)
    simp [erase_eq_of_notMem hd,erase_eq_of_notMem no]
  · simp [erase_eq_of_notMem hc, mul_comm]
  · simp [erase_eq_of_notMem hc,erase_eq_of_notMem hd]

private lemma crossSum (c d : C) (hne : c ≠ d) :
    ((∑ g ∈ starChoices U L, missed c g * missed d g) * (starChoices U L).card) ≤
       (∑ g ∈ starChoices U L, missed c g) * (∑ g ∈ starChoices U L, missed d g) := by
  rw [doubleMissSum,singleMissSum,singleMissSum]
  have size : (starChoices U L).card = ∏ i ∈ U, (L i).card := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card)]
  rw [size,Nat.cast_prod,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => eraseCross (L i) c d hne)

/-- The expected number of unused colours in a uniform independent choice from nonempty lists. -/
theorem sumMissCount (pos : ∀ i ∈ U, 0 < (L i).card) :
    (∑ g ∈ starChoices U L, (missCount g : ℝ)) = (starChoices U L).card * starMean U L := by
  classical
  simp_rw [← missedSum]
  rw [sum_comm,starMean,mul_sum]
  have size : (starChoices U L).card = ∏ i ∈ U, (L i).card := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card)]
  rw [size,Nat.cast_prod]
  apply sum_congr rfl
  intro c _
  rw [singleMissSum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  field_simp [show ((L i).card : ℝ) ≠ 0 by exact_mod_cast (pos i hi).ne']

/-- Pairwise negative correlation of missing colours bounds the variance by the mean. -/
theorem missingSecondMoment (pos : ∀ i ∈ U, 0 < (L i).card) :
    (∑ g ∈ starChoices U L, (missCount g : ℝ)^2) ≤
      (starChoices U L).card * (starMean U L + (starMean U L)^2) := by
  classical
  let S := starChoices U L
  let n := (S.card : ℝ)
  let a (c : C) := ∑ g ∈ S, missed c g
  have hn : 0 < n := by
    dsimp [n,S]
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card)]
    exact_mod_cast Finset.prod_pos pos
  have sp := sumMissCount U L pos
  have av : ∑ c, a c = n * starMean U L := by
    dsimp only [a,S,n]; rw [sum_comm]; simpa only [missedSum] using sp
  have each (c d : C) : n * (∑ g ∈ S, missed c g * missed d g) ≤
      a c * a d + (if c = d then n * a c else 0) := by
    by_cases eq : c = d
    · subst d
      have sq (g : U → C) : missed c g * missed c g = missed c g := by unfold missed; split <;> norm_num
      simp only [sq,ite_true]
      nlinarith [sq_nonneg (a c)]
    · simpa only [eq,ite_false,add_zero,mul_comm n] using crossSum U L c d eq
  have total := sum_le_sum (s := (univ : Finset C)) (fun c _ =>
    sum_le_sum (s := (univ : Finset C)) (fun d _ => each c d))
  have left (c : C) : (∑ d, n * ∑ g ∈ S, missed c g * missed d g) =
      n * ∑ g ∈ S, missed c g * (missCount g : ℝ) := by
    rw [← mul_sum,sum_comm]; congr 1; apply sum_congr rfl; intro g _; rw [← mul_sum,missedSum]
  have right (c : C) : (∑ d, (a c * a d + if c=d then n * a c else 0)) =
      a c * (∑ d, a d) + n * a c := by rw [sum_add_distrib,←mul_sum]; simp
  simp_rw [left,right] at total
  rw [←mul_sum,sum_comm,sum_add_distrib,←sum_mul,←mul_sum,av] at total
  have inside (g : U → C) : (∑ c, missed c g * (missCount g : ℝ)) = (missCount g : ℝ)^2 := by
    rw [←sum_mul,missedSum,sq]
  simp_rw [inside] at total
  apply (le_of_mul_le_mul_left (a := n) · hn)
  dsimp only [S,n] at total ⊢
  nlinarith only [total]

end Choice

/-- A second-moment bound on a single atom, obtained by Cauchy–Schwarz on its complement. -/
theorem singletonAtomOfMoment {Ω : Type*} (S : Finset Ω) (X : Ω → ℕ) {μ : ℝ}
    (hN : 0 < S.card) (mean : (∑ g ∈ S, (X g : ℝ)) = S.card * μ)
    (moment : (∑ g ∈ S, (X g : ℝ)^2) ≤ S.card * (μ + μ^2)) :
    ((S.filter (fun g => X g = 1)).card : ℝ) * (μ + (μ-1)^2) ≤ S.card * μ := by
  classical
  let K := S.filter (fun g => X g = 1)
  let T := S.filter (fun g => X g ≠ 1)
  have split := card_filter_add_card_filter_not (s := S) (p := fun g => X g = 1)
  have count : (K.card : ℝ) + T.card = S.card := by exact_mod_cast split
  have splitSum (f : Ω → ℝ) (vanish : ∀ g ∈ K, f g = 0) :
      ∑ g ∈ T, f g = ∑ g ∈ S, f g := by
    have z := sum_filter_add_sum_filter_not S (fun g => X g = 1) f
    change (∑ g ∈ K, f g) + (∑ g ∈ T, f g) = ∑ g ∈ S, f g at z
    simpa only [sum_eq_zero vanish,zero_add] using z
  have m : ∑ g ∈ T, ((X g : ℝ)-1) = S.card * (μ-1) := by
    rw [splitSum, sum_sub_distrib,mean]; simp; ring
    intro g hg
    simp [(mem_filter.mp hg).2]
  have v : ∑ g ∈ T, ((X g : ℝ)-1)^2 ≤ S.card * (μ+(μ-1)^2) := by
    rw [splitSum]
    simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2-2*x+1 by intro x; ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,mean]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    linarith only [moment]
    intro g hg
    simp [(mem_filter.mp hg).2]
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun g => (X g : ℝ) - 1)
  rw [m] at cs
  have chain := cs.trans (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _))
  have hS : (0:ℝ) < S.card := Nat.cast_pos.mpr hN
  rw [show (T.card : ℝ) = S.card - K.card by linarith] at chain
  change (K.card : ℝ) * _ ≤ _
  exact (le_of_mul_le_mul_left (a := (S.card : ℝ)) (by nlinarith only [chain]) hS)

/-- For any finite independent coupon family, the atom at one missing colour is bounded by
its mean times the reciprocal of its mean plus squared distance from one. -/
theorem singletonStarAtom {I C : Type*} [DecidableEq I] [Fintype C] [DecidableEq C]
    (U : Finset I) (L : I → Finset C) (pos : ∀ i ∈ U, 0 < (L i).card) :
    (((starChoices U L).filter (fun g => missCount g = 1)).card : ℝ) *
      (starMean U L + (starMean U L - 1)^2) ≤ (starChoices U L).card * starMean U L := by
  apply singletonAtomOfMoment _ _ _ (sumMissCount U L pos) (missingSecondMoment U L pos)
  rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card)]
  exact Finset.prod_pos pos

end TriangleFreeTransition
