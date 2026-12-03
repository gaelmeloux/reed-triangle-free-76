import Cap77OneRow
import Cap77RebalancedGraph

namespace TriangleFreeTransition.Cap77ZeroFibre

open Finset UpperBinomial UpperCount Cap79Prefix

private theorem replicateExpansion (n : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    bernoulli (List.replicate n p) F 0 = binomial n p F := by
  have expansion (m k : ℕ) :
      bernoulli (List.replicate m p) F k =
      ∑ S ∈ (range m).powerset, p^S.card*(1-p)^(m-S.card)*F (k+S.card) := by
    induction m generalizing k with
    | zero => simp [UpperBinomial.bernoulli]
    | succ m ih =>
      rw [List.replicate_succ,UpperBinomial.bernoulli,ih k,ih (k+1),mul_sum,mul_sum,range_add_one,
        sum_powerset_insert (notMem_range_self : m ∉ range m)]
      congr 1
      · apply sum_congr rfl
        intro S hS
        have bound : S.card ≤ m := by simpa using card_le_card (mem_powerset.mp hS)
        rw [show m+1-S.card = (m-S.card)+1 by omega,pow_succ]
        ring
      · apply sum_congr rfl
        intro S hS
        have fresh := notMem_mono (mem_powerset.mp hS) (notMem_range_self : m ∉ range m)
        rw [card_insert_of_notMem fresh,Nat.add_sub_add_right,pow_succ,
          show k+1+S.card = k+(S.card+1) by omega]
        ring
  rw [expansion]
  simp only [Nat.zero_add]
  rw [sum_powerset_apply_card (fun j => p^j*(1-p)^(n-j)*F j),card_range]
  simp only [binomial,nsmul_eq_mul,mul_assoc]

/-- For a decreasing payoff the binomial expectation decreases with its
success probability. The three coefficients couple two ordered Bernoulli draws. -/
theorem binomialAntitone (n : ℕ) (F : ℕ → ℝ) (hF : Antitone F)
    {lo hi : ℝ} (h0 : 0 ≤ lo) (order : lo ≤ hi) (h1 : hi ≤ 1) :
    binomial n hi F ≤ binomial n lo F := by
  have couple (m a b : ℕ) (ab : a ≤ b) :
      bernoulli (List.replicate m hi) F b ≤ bernoulli (List.replicate m lo) F a := by
    induction m generalizing a b with
    | zero => exact hF ab
    | succ m ih =>
      simp only [List.replicate_succ,UpperBinomial.bernoulli]
      linarith only [mul_le_mul_of_nonneg_left (ih a b ab) (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left (ih (a+1) (b+1) (Nat.succ_le_succ ab)) h0,
        mul_le_mul_of_nonneg_left (ih a (b+1) (ab.trans (Nat.le_succ b))) (sub_nonneg.mpr order)]
  simpa only [replicateExpansion] using couple n 0 0 le_rfl

theorem phiAntitone : Antitone phi := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases small : k < 8
  · interval_cases k <;> norm_num [phi,w]
  · simp [phiTail _ (show 8 ≤ k by omega),phiTail _ (show 8 ≤ k+1 by omega)]

variable {I : Type*}

noncomputable def widthCost (U : Finset I) (s : I → ℕ) : ℝ :=
  ∑ i ∈ U, (s i:ℝ)*Cap79Mean.logCost (s i)

noncomputable def rootProduct (U : Finset I) (s : I → ℕ) : ℝ :=
  (∏ i ∈ U, (1-1/(s i:ℝ))^(s i))^(1/40 : ℝ)

theorem costRange (s : ℕ) (two : 2 ≤ s) :
    1 ≤ (s:ℝ)*Cap79Mean.logCost s ∧ (s:ℝ)*Cap79Mean.logCost s ≤ 53/38 := by
  have sp : (2:ℝ) ≤ s := by exact_mod_cast two
  have sn : (0:ℝ) < s := by linarith
  have den : 0 < (s:ℝ)-1 := by linarith
  have ratio := div_pos sn den
  unfold Cap79Mean.logCost
  constructor
  · have low := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ratio) sn.le
    rw [inv_div] at low
    have e : (s:ℝ)*(1-((s:ℝ)-1)/(s:ℝ))=1 := by field_simp; ring
    rwa [e] at low
  · by_cases small : s ≤ 3
    · have v : ((s:ℝ)/((s:ℝ)-1))^s ≤ 4 := by interval_cases s <;> norm_num
      have h := Real.log_le_log (pow_pos ratio _) v
      rw [Real.log_pow,show (4:ℝ) = 2^(2:ℕ) by norm_num,Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h,Real.log_two_lt_d9]
    · have four : (4:ℝ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) sn.le
      have c : (s:ℝ)*((s:ℝ)/((s:ℝ)-1)-1) = (s:ℝ)/((s:ℝ)-1) := by
        field_simp [den.ne']; ring
      rw [c] at h
      exact h.trans ((div_le_iff₀ den).mpr (by linarith))

/-- Both coordinates of every allowed histogram lie in the initial 668-leaf chart rectangle. -/
theorem initialBounds (U : Finset I) (s : I → ℕ) (count : U.card = 76)
    (widths : ∀ i ∈ U, 2 ≤ s i ∧ s i ≤ 40) :
    19/10 ≤ (∑ i ∈ U, 1/(s i:ℝ)) ∧ (∑ i ∈ U, 1/(s i:ℝ)) ≤ 38 ∧
    76 ≤ widthCost U s ∧ widthCost U s ≤ 106 := by
  have lo (i) (hi : i ∈ U) : (1/40:ℝ) ≤ 1/(s i:ℝ) := by
    have two : (2:ℝ) ≤ s i := by exact_mod_cast (widths i hi).1
    exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (widths i hi).2)
  have hi (i) (mem : i ∈ U) : 1/(s i:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (widths i mem).1)
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  have c := sum_le_sum (s:=U) fun i mem => (costRange (s i) (widths i mem).1).1
  have d := sum_le_sum (s:=U) fun i mem => (costRange (s i) (widths i mem).1).2
  simp only [sum_const,count,nsmul_eq_mul,Nat.cast_ofNat] at l h c d
  unfold widthCost
  exact ⟨by linarith only [l],by linarith only [h],by linarith only [c],by linarith only [d]⟩

/-- The exact fortieth root has the cost coordinate used by the width chart. -/
theorem rootProduct_eq_exp (U : Finset I) (s : I → ℕ) (wide : ∀ i ∈ U, 2 ≤ s i) :
    rootProduct U s = Real.exp (-(widthCost U s)/40) := by
  have row (i : I) (hi : i ∈ U) :
      (1-1/(s i:ℝ))^(s i) = Real.exp (-((s i:ℝ)*Cap79Mean.logCost (s i))) := by
    have two : (2:ℝ) ≤ s i := by exact_mod_cast wide i hi
    have p : (0:ℝ) < s i := by linarith
    have d : 0 < (s i:ℝ)-1 := by linarith
    have base : 1-1/(s i:ℝ) = Real.exp (-Cap79Mean.logCost (s i)) := by
      rw [Cap79Mean.logCost,Real.exp_neg,Real.exp_log (div_pos p d),inv_div]
      field_simp [p.ne']
    rw [base,←Real.exp_natCast_mul,mul_neg]
  unfold rootProduct widthCost
  rw [prod_congr rfl row,←Real.exp_sum,sum_neg_distrib,←Real.exp_mul]
  congr 1
  ring

variable [DecidableEq I]

private theorem choicesMass (U : Finset I) (L : I → Finset (Fin 40)) :
    ((starChoices U L).card:ℝ) = ∏ i ∈ U, ((L i).card:ℝ) := by
  rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun i => (L i).card),Nat.cast_prod]

/-- Full-palette AM–GM with all list widths and incidences retained. -/
theorem geometricMeanLower (U : Finset I) (L : I → Finset (Fin 40))
    (wide : ∀ i ∈ U, 2 ≤ (L i).card) :
    40*rootProduct U (fun i => (L i).card) ≤ starMean U L := by
  classical
  have pos (i) (hi : i ∈ U) : 0 < (L i).card := lt_of_lt_of_le (by decide) (wide i hi)
  have empty : Cap79Singletons.singles U L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨mem,one⟩ := mem_filter.mp hi
    have two := wide i mem
    omega
  have bound := Cap79Mean.meanOn U L univ pos (by simp [empty]) (by simp)
  simp only [empty,sdiff_empty,card_univ,Fintype.card_fin,Nat.cast_ofNat] at bound
  have small (i : I) : min (L i).card 40 = (L i).card := min_eq_left (by
    simpa using card_le_card (subset_univ (L i)))
  simp_rw [small] at bound
  simpa only [rootProduct_eq_exp U _ wide,widthCost,starMean,avoidCoupon] using bound

/-- A nonempty star necessarily hits a colour on every positive-mass filling. -/
theorem exactMeanUpper (U : Finset I) (L : I → Finset (Fin 40)) (used : U.Nonempty)
    (pos : ∀ i ∈ U, 0 < (L i).card) : starMean U L ≤ 39 := by
  classical
  obtain ⟨i,hi⟩ := used
  have missing (f : U → Fin 40) : (missCount f:ℝ) ≤ 39 := by
    have count := card_pos.mpr (show (univ.image f).Nonempty from
      ⟨f ⟨i,hi⟩,mem_image_of_mem f (mem_univ _)⟩)
    unfold missCount
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact_mod_cast (by omega : 40 - (univ.image f).card ≤ 39)
  have total := sum_le_sum (s:=starChoices U L) (fun f _ => missing f)
  rw [sumMissCount U L pos,sum_const,nsmul_eq_mul] at total
  have mass : 0 < ((starChoices U L).card:ℝ) := by
    rw [choicesMass]
    exact prod_pos (fun i hi => by exact_mod_cast pos i hi)
  exact (mul_le_mul_iff_right₀ mass).mp total

/-- Every valid lower probability is permitted, including a rounded chart endpoint. -/
theorem trueMarkAt (U : Finset I) (L : I → Finset (Fin 40)) (used : U.Nonempty)
    (pos : ∀ i ∈ U, 0 < (L i).card) (p : ℝ) (pn : 0 ≤ p) (lower : 39*p ≤ starMean U L) :
    Cap77RebalancedGraph.Pays U L (binomial 39 p phi) := by
  have mono := binomialAntitone 39 phi phiAntitone pn
    (show p ≤ starMean U L/39 by linarith only [lower])
    (show starMean U L/39 ≤ 1 by linarith only [exactMeanUpper U L used pos])
  have h := (Cap77OneRow.trueMark U L used pos).trans (mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg _))
  rw [choicesMass] at h
  exact h

theorem trueMarkGeometric (U : Finset I) (L : I → Finset (Fin 40)) (used : U.Nonempty)
    (wide : ∀ i ∈ U, 2 ≤ (L i).card) :
    Cap77RebalancedGraph.Pays U L (binomial 39 (40*rootProduct U (fun i => (L i).card)/39) phi) := by
  apply trueMarkAt U L used (fun i hi => lt_of_lt_of_le (by decide) (wide i hi))
  · rw [rootProduct_eq_exp U _ wide]; positivity
  · linarith only [geometricMeanLower U L wide]

/-- A histogram inequality depends solely on the row widths. -/
def ScalarLaw (I : Type*) [DecidableEq I] : Prop :=
  ∀ (U : Finset I) (s : I → ℕ), U.card = 76 → (∀ i ∈ U, 2 ≤ s i ∧ s i ≤ 40) →
    binomial 39 (40*rootProduct U s/39) phi ≤ Cap77RebalancedGraph.price76 U s

/-- Raw categorical fillings at degree 76, with all incidences arbitrary.
The sole histogram premise has no label or graph data. -/
theorem rawZero76 (scalar : ScalarLaw I) (U : Finset I) (count : U.card = 76)
    (L : I → Finset (Fin 40)) (wide : ∀ i ∈ U, 2 ≤ (L i).card) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) := by
  have used : U.Nonempty := card_pos.mp (by omega)
  have price := scalar U (fun i => (L i).card) count (fun i hi =>
    ⟨wide i hi,by simpa using card_le_card (subset_univ (L i))⟩)
  exact (trueMarkGeometric U L used wide).trans (mul_le_mul_of_nonneg_left price
    (prod_nonneg (fun _ _ => Nat.cast_nonneg _)))

end TriangleFreeTransition.Cap77ZeroFibre
