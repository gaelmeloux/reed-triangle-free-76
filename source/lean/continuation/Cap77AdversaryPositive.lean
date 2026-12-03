import Cap77Narrow
import Cap77NarrowBinary

namespace TriangleFreeTransition.Cap77AdversaryPositive

open Finset Cap77MarkedMiss
noncomputable section

variable {I C J : Type*} [DecidableEq I] [DecidableEq C]

/-- Probability of missing a specified label in the independent draws. -/
def miss (W : Finset I) (L : I → Finset C) (c : C) : ℝ :=
  ∏ i ∈ W, avoidCoupon (L i) c

/-- Product of all single-label miss probabilities on a tracked set, organized by row. -/
def rowProduct (W : Finset I) (L : I → Finset C) (S : Finset C) : ℝ :=
  ∏ i ∈ W, ((((L i).card-1:ℕ):ℝ)/((L i).card:ℝ))^((S ∩ L i).card)

def block [DecidableEq J] (S : Finset C) (key : C → J) (j : J) : Finset C :=
  S.filter fun c => key c=j

def eligible [Fintype C] (W : Finset I) (L : I → Finset C) : Finset C :=
  univ.filter fun c => ∀ i ∈ W, ((L i).erase c).Nonempty

omit [DecidableEq I] in
private theorem missNonneg (W : Finset I) (L : I → Finset C) (c : C) : 0 ≤ miss W L c := by
  unfold miss avoidCoupon
  positivity

omit [DecidableEq I] in
theorem subsetProduct (W : Finset I) (L : I → Finset C) (S : Finset C)
    (rows : ∀ i ∈ W, (L i).Nonempty) :
    (∏ c ∈ S, miss W L c) = rowProduct W L S := by
  classical
  unfold miss rowProduct
  rw [prod_comm]
  apply prod_congr rfl
  intro i hi
  have form (c : C) : avoidCoupon (L i) c =
      (if c ∈ L i then (((L i).card-1:ℕ):ℝ)/((L i).card:ℝ) else 1) := by
    by_cases h : c ∈ L i
    · simp [avoidCoupon,h,card_erase_of_mem]
    · simp [avoidCoupon,h,erase_eq_of_notMem, (Nat.cast_ne_zero.mpr (card_pos.mpr (rows i hi)).ne' : ((L i).card:ℝ)≠0)]
  simp_rw [form]
  rw [←prod_filter]
  simp [filter_mem_eq_inter,div_pow]

omit [DecidableEq I] in
theorem subsetMean (W : Finset I) (L : I → Finset C) (S : Finset C) (q : ℝ)
    (rows : ∀ i ∈ W, (L i).Nonempty) (hq : 0 ≤ q)
    (wit : q^S.card ≤ rowProduct W L S) : (S.card:ℝ)*q ≤ ∑ c ∈ S, miss W L c := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  · rw [←subsetProduct W L S rows] at wit
    simpa using Cap77NarrowBinary.mixedMass S hn (miss W L) (fun _ => 1) q 1
      (fun c _ => missNonneg W L c) (by simp) hq zero_le_one wit (by simp)

omit [DecidableEq I] in
theorem eraseMass (W : Finset I) (L : I → Finset C) (c : C)
    (rows : ∀ i ∈ W, (L i).Nonempty) :
    (∏ i ∈ W, (((L i).erase c).card:ℝ)) = (∏ i ∈ W, ((L i).card:ℝ))*miss W L c := by
  rw [miss,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  unfold avoidCoupon
  field_simp [Nat.cast_ne_zero.mpr (card_pos.mpr (rows i hi)).ne']

theorem binaryCap [Fintype C] (W B : Finset I) (sub : B ⊆ W) (L : I → Finset C)
    (rows : ∀ i ∈ W, (L i).Nonempty) (binary : ∀ i ∈ B, (L i).card=2) (c : C) :
    miss W L c ≤ (1/2:ℝ) ^ Cap77Narrow.incidence B L c := by
  have pos : 0 < ∏ i ∈ W, ((L i).card:ℝ) :=
    prod_pos fun i hi => by exact_mod_cast card_pos.mpr (rows i hi)
  have h := Cap77Narrow.binaryErasure W B sub L binary c
  rw [eraseMass W L c rows] at h
  exact (mul_le_mul_iff_right₀ pos).mp h

omit [DecidableEq I] in
private theorem missOutside [Fintype C] (W : Finset I) (L : I → Finset C) (c : C)
    (hc : c ∉ eligible W L) : miss W L c = 0 := by
  classical
  simp only [eligible,mem_filter,mem_univ,true_and,not_forall] at hc
  obtain ⟨i,hi,h0⟩ := hc
  have hz := not_nonempty_iff_eq_empty.mp h0
  apply prod_eq_zero hi
  simp [avoidCoupon,hz]

omit [DecidableEq I] in
private theorem remainingPositive (W : Finset I) (L : I → Finset (Fin 40)) {c : Fin 40}
    (hc : c ∈ eligible W L) (i : I) (hi : i ∈ W) : (remainingRow c (L i)).Nonempty := by
  obtain ⟨b,hb⟩ := (mem_filter.mp hc).2 i hi
  obtain ⟨hne,hin⟩ := mem_erase.mp hb
  obtain ⟨d,rfl⟩ := Fin.exists_succAbove_eq hne
  exact ⟨d,mem_filter.mpr ⟨mem_univ d,hin⟩⟩

/-- Every marked sample is an actual word of the original list system. Geometric lower
witnesses involve only row widths and intersections in the conditional, erased system. -/
theorem markedListBound (W : Finset I) (L : I → Finset (Fin 40))
    (rows : ∀ i ∈ W, (L i).Nonempty) (K : Fin 40 → Finset (Fin 39)) (q : Fin 40 → ℝ)
    (hq : ∀ c ∈ eligible W L, 0 ≤ q c ∧ q c ≤ 1)
    (wit : ∀ c ∈ eligible W L, (q c)^(K c).card ≤ rowProduct W (fun i => remainingRow c (L i)) (K c)) :
    (∑ f ∈ starChoices W L, UpperCount.w (missCount f)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*
        ∑ c ∈ eligible W L, miss W L c * Cap79Prefix.binomial (K c).card (q c) (share UpperCount.w) := by
  classical
  let qq (c : Fin 40) := if c ∈ eligible W L then q c else 0
  have hqq (c) : 0 ≤ qq c ∧ qq c ≤ 1 := by
    by_cases h : c ∈ eligible W L
    · simpa [qq,h] using hq c h
    · simp [qq,h]
  have means (c) : ((K c).card:ℝ)*qq c ≤ ∑ j ∈ K c, ∏ i ∈ W, avoidCoupon (remainingRow c (L i)) j := by
    by_cases h : c ∈ eligible W L
    · simpa [qq,h,miss] using subsetMean W (fun i => remainingRow c (L i)) (K c)
        (q c) (remainingPositive W L h) (hq c h).1 (wit c h)
    · simp only [qq,h,ite_false,mul_zero]
      exact sum_nonneg fun j _ => missNonneg W (fun i => remainingRow c (L i)) j
  apply (markedBinomial W L _ (by rfl) inheritedShape.1 inheritedShape.2 K qq hqq means).trans_eq
  simp_rw [eraseMass W L _ rows, mul_assoc]
  rw [←mul_sum]
  congr 1
  rw [←sum_subset (subset_univ (eligible W L)) (f:=fun c => miss W L c *
      Cap79Prefix.binomial (K c).card (qq c) (share UpperCount.w))
    (fun c _ hc => by rw [missOutside W L c hc,zero_mul])]
  apply sum_congr rfl
  intro c hc
  simp [qq,hc]

omit [DecidableEq I] in
private theorem relabelledCard (c : Fin 40) (A : Finset (Fin 40)) :
    (remainingRow c A).card = (A.erase c).card := by
  have image : (remainingRow c A).image c.succAbove = A.erase c := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨c.succAbove_ne y,(mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨hne,hin⟩ := mem_erase.mp hx
      obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hin⟩,rfl⟩
  rw [←image,card_image_of_injective _ c.succAbove_right_injective]

/-- The conditional binary exponent is the sum of the original binary incidences
over the retained peers. Rows that force a peer contribute zero on the tracked set. -/
theorem binaryTracking (W B : Finset I) (sub : B ⊆ W) (L : I → Finset (Fin 40))
    (binary : ∀ i ∈ B, (L i).card=2) (c : Fin 40) (K : Finset (Fin 39))
    (omitPeers : ∀ i ∈ B, c ∈ L i → Disjoint K (remainingRow c (L i))) :
    rowProduct W (fun i => remainingRow c (L i)) K =
      rowProduct (W \ B) (fun i => remainingRow c (L i)) K *
      (1/2:ℝ)^(∑ j ∈ K, Cap77Narrow.incidence B L (c.succAbove j)) := by
  classical
  let R i := remainingRow c (L i)
  have counts (i : I) : (K ∩ R i).card =
      ∑ j ∈ K, if c.succAbove j ∈ L i then 1 else 0 := by
    rw [←card_filter]
    congr 1
    ext j
    simp [R,remainingRow]
  have total : (∑ i ∈ B, (K ∩ R i).card) = ∑ j ∈ K, Cap77Narrow.incidence B L (c.succAbove j) := by
    simp_rw [counts]
    rw [sum_comm]
    simp only [Cap77Narrow.incidence,card_filter]
  have component : rowProduct B R K = (1/2:ℝ)^(∑ i ∈ B, (K ∩ R i).card) := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i hi
    by_cases h : c ∈ L i
    · have eq : K ∩ R i = ∅ := disjoint_iff_inter_eq_empty.mp (omitPeers i hi h)
      simp [eq]
    · have sz : (R i).card=2 := by simp [R,relabelledCard,erase_eq_of_notMem h,binary i hi]
      norm_num [sz]
  change rowProduct W R K = rowProduct (W \ B) R K * _
  rw [←total,←component]
  exact (prod_sdiff sub).symm

variable [Fintype J] [DecidableEq J]

/-- Right side of the grouped dual, allowing a cap and a floor only on each
group's mean. Empty groups add zero. -/
def dualValue (S : Finset C) (key : C → J) (score e lo hi : J → ℝ)
    (a lam g r : ℝ) : ℝ :=
  lam*a + (∑ j : J, let v : ℝ := (block S key j).card
    let d := score j-lam+e j
    max (v*lo j*d) (v*hi j*d)) - (S.card:ℝ)*g*r

omit [DecidableEq C] in
/-- This is the weighted-group form of the binary dual. Endpoints apply to
the group's total mass while the geometric witness still uses the true marginals. -/
theorem groupDual (S : Finset C) (hne : S.Nonempty) (key : C → J) (p : C → ℝ)
    (score e lo hi : J → ℝ) (a lam g r : ℝ) (hp : ∀ c ∈ S, 0 ≤ p c)
    (he : ∀ j, 0 ≤ e j) (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (gp : g^S.card ≤ ∏ c ∈ S, p c) (er : r^S.card ≤ ∏ j : J, (e j)^(block S key j).card)
    (cut : ∑ c ∈ S, p c ≤ a)
    (bounds : ∀ j, ((block S key j).card:ℝ)*lo j ≤ ∑ c ∈ block S key j, p c ∧
      (∑ c ∈ block S key j, p c) ≤ ((block S key j).card:ℝ)*hi j) :
    (∑ c ∈ S, p c*score (key c)) ≤ dualValue S key score e lo hi a lam g r := by
  classical
  let d (j : J) := score j-lam+e j
  have witness : r^S.card ≤ ∏ c ∈ S, e (key c) := by
    rw [←prod_fiberwise' S key e]
    simpa only [block,prod_const] using er
  have mix := Cap77NarrowBinary.mixedMass S hne p (fun c => e (key c)) g r hp
    (fun c _ => he (key c)) hg hr gp witness
  have endp : (∑ c ∈ S, p c*d (key c)) ≤
      ∑ j : J, max (((block S key j).card:ℝ)*lo j*d j) (((block S key j).card:ℝ)*hi j*d j) := by
    rw [←sum_fiberwise S key (fun c => p c*d (key c))]
    apply sum_le_sum
    intro j _
    have eq : (∑ c ∈ block S key j, p c*d (key c)) = (∑ c ∈ block S key j, p c)*d j := by
      rw [sum_mul]
      exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
    change (∑ c ∈ block S key j, p c*d (key c)) ≤ _
    rw [eq]
    exact Cap77NarrowBinary.endpoint _ _ _ _ (bounds j).1 (bounds j).2
  calc
    _ = lam*(∑ c ∈ S, p c)+(∑ c ∈ S, p c*d (key c))-(∑ c ∈ S, p c*e (key c)) := by
      rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun c _ => by dsimp [d]; ring
    _ ≤ _ := by
      unfold dualValue
      dsimp only
      linarith only [endp,mix,mul_le_mul_of_nonneg_left cut hlam]

omit [DecidableEq C] in
/-- Exact power comparison used to accept a rounded certificate. The quantity
multiplying the root is the number of eligible colours times the per-colour g. -/
theorem powerCheck (S : Finset C) (hn : S.Nonempty) (key : C → J) (score e lo hi : J → ℝ)
    (a lam g z : ℝ) (hg : 0 < g) (he : ∀ j, 0 ≤ e j)
    (test : dualValue S key score e lo hi a lam g 0 ≤ z ∨
      ((dualValue S key score e lo hi a lam g 0-z)/((S.card:ℝ)*g))^S.card ≤
        ∏ j : J, (e j)^(block S key j).card) :
    ∃ r : ℝ, 0 ≤ r ∧ r^S.card ≤ ∏ j : J, (e j)^(block S key j).card ∧
      dualValue S key score e lo hi a lam g r ≤ z := by
  let A := dualValue S key score e lo hi a lam g 0
  have pos : 0 < (S.card:ℝ)*g := mul_pos (by exact_mod_cast card_pos.mpr hn) hg
  by_cases ok : A ≤ z
  · refine ⟨0,le_rfl,?_,ok⟩
    rw [zero_pow (card_pos.mpr hn).ne']
    exact prod_nonneg fun j _ => pow_nonneg (he j) _
  · have check := test.resolve_left ok
    refine ⟨(A-z)/((S.card:ℝ)*g), div_nonneg (sub_nonneg.mpr (le_of_not_ge ok)) pos.le,check,?_⟩
    have clear : (S.card:ℝ)*g*((A-z)/((S.card:ℝ)*g))=A-z := by field_simp
    have eq : dualValue S key score e lo hi a lam g ((A-z)/((S.card:ℝ)*g)) =
        A-(S.card:ℝ)*g*((A-z)/((S.card:ℝ)*g)) := by simp [A,dualValue]
    rw [eq,clear]
    linarith only

/-- Arithmetic branches of the finite checker, including infeasibility of the
low-mean cutoff. Every power has a nonnegative base when that branch is needed. -/
def accepts (S : Finset C) (key : C → J) (score e lo hi : J → ℝ) (a lam g z : ℝ) : Prop :=
  a < ∑ j : J, ((block S key j).card:ℝ)*lo j ∨
    (0 < g ∧ (dualValue S key score e lo hi a lam g 0 ≤ z ∨
      ((dualValue S key score e lo hi a lam g 0-z)/((S.card:ℝ)*g))^S.card ≤
       ∏ j : J, (e j)^(block S key j).card))

/-- A finite dual certificate bounds the actual list-word mass. Every geometric
witness is a product of explicit per-row cardinalities. The binary caps and the
erased-trial means are derived here. The cutoff selects the low-mean branch. -/
theorem actualGroupedDual (W B : Finset I) (sub : B ⊆ W) (L : I → Finset (Fin 40))
    (rows : ∀ i ∈ W, (L i).Nonempty) (binary : ∀ i ∈ B, (L i).card=2)
    (hne : (eligible W L).Nonempty) (key : Fin 40 → J) (K : Fin 40 → Finset (Fin 39))
    (trials degree : J → ℕ) (q score e lo : J → ℝ) (a lam g z : ℝ)
    (sizes : ∀ c ∈ eligible W L, (K c).card = trials (key c))
    (degrees : ∀ c ∈ eligible W L, Cap77Narrow.incidence B L c = degree (key c))
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (he : ∀ j, 0 ≤ e j) (hl : ∀ j, 0 ≤ lo j)
    (hlam : 0 ≤ lam)
    (rounded : ∀ j, Cap79Prefix.binomial (trials j) (q j) (share UpperCount.w) ≤ score j)
    (conditional : ∀ c ∈ eligible W L, (q (key c))^(K c).card ≤
      rowProduct W (fun i => remainingRow c (L i)) (K c))
    (original : g^(eligible W L).card ≤ rowProduct W L (eligible W L))
    (group : ∀ j, (lo j)^(block (eligible W L) key j).card ≤ rowProduct W L (block (eligible W L) key j))
    (checked : accepts (eligible W L) key score e lo (fun j => (1/2:ℝ)^(degree j)) a lam g z)
    (cut : (∑ c ∈ eligible W L, miss W L c) ≤ a) :
    (∑ f ∈ starChoices W L, UpperCount.w (missCount f)) ≤ (∏ i ∈ W, ((L i).card:ℝ))*z := by
  classical
  let S := eligible W L
  have base := markedListBound W L rows K (fun c => q (key c)) (fun c _ => hq (key c)) conditional
  have hrows : 0 ≤ ∏ i ∈ W, ((L i).card:ℝ) := prod_nonneg fun i _ => Nat.cast_nonneg _
  have low (j : J) : ((block S key j).card:ℝ)*lo j ≤ ∑ c ∈ block S key j, miss W L c :=
    subsetMean W L _ _ rows (hl j) (group j)
  obtain empty | ⟨hg,accepted⟩ := checked
  · have total := sum_le_sum (s:=univ) (fun j _ => low j)
    simp only [block,sum_fiberwise] at total
    exact False.elim (not_lt_of_ge (total.trans cut) empty)
  obtain ⟨r,hr,witness,paid⟩ := powerCheck S hne key score e lo _ a lam g z hg he accepted
  apply base.trans (mul_le_mul_of_nonneg_left (_root_.le_trans _ paid) hrows)
  have shape : (∑ c ∈ S, miss W L c*Cap79Prefix.binomial (K c).card (q (key c)) (share UpperCount.w)) ≤
      ∑ c ∈ S, miss W L c*score (key c) := by
    apply sum_le_sum
    intro c hc
    rw [sizes c hc]
    exact mul_le_mul_of_nonneg_left (rounded (key c)) (missNonneg W L c)
  apply shape.trans
  apply groupDual S hne key (miss W L) score e lo _ a lam g r
    (fun c _ => missNonneg W L c) he hlam hg.le hr
  · simpa only [subsetProduct W L S rows] using original
  · exact witness
  · exact cut
  · intro j
    refine ⟨low j, ?_⟩
    calc
      _ ≤ ∑ _c ∈ block S key j, (1/2:ℝ)^(degree j) := by
        apply sum_le_sum
        intro c hc
        obtain ⟨hs,ck⟩ := mem_filter.mp hc
        simpa only [degrees c hs,ck] using binaryCap W B sub L rows binary c
      _ = _ := by simp

/-- A geometric lower bound on a two-colour group need not bound either
individual marginal. The group consists of colours 0 and 1. -/
theorem groupFloorControl :
    let W : Finset ℕ := {0,1}
    let L (i : ℕ) : Finset ℕ := if i=0 then {0,1} else {0,2}
    let S : Finset ℕ := {0,1}
    (1/3:ℝ)^S.card ≤ rowProduct W L S ∧ miss W L 0 < 1/3 := by
  dsimp only
  let W : Finset ℕ := {0,1}
  let L (i : ℕ) : Finset ℕ := if i=0 then {0,1} else {0,2}
  let S : Finset ℕ := {0,1}
  have h0 : miss W L 0 = 1/4 := by norm_num [miss,avoidCoupon,W,L]
  have h1 : miss W L 1 = 1/2 := by norm_num [miss,avoidCoupon,W,L]
  have rows : ∀ i ∈ W, (L i).Nonempty := by simp [W,L]
  change (1/3:ℝ)^S.card ≤ rowProduct W L S ∧ miss W L 0 < 1/3
  rw [←subsetProduct W L S rows,h0]
  norm_num [S,h0,h1]

/-- A projected binary row with a forced endpoint and another with two eligible
endpoints leave two incidences after erasing colour 0. -/
theorem forcedEndpointControl :
    let L (i : ℕ) : Finset (Fin 40) := if i=0 then {0,1} else if i=1 then {2,3} else {1}
    let K : Finset (Fin 39) := {1,2}
    let B : Finset ℕ := {0,1}
    (∑ j ∈ K, Cap77Narrow.incidence B L ((0:Fin 40).succAbove j))=2 ∧
      rowProduct ({0,1,2}:Finset ℕ) (fun i => remainingRow (0:Fin 40) (L i)) K = 1/4 := by
  let L (i : ℕ) : Finset (Fin 40) := if i=0 then {0,1} else if i=1 then {2,3} else {1}
  let K : Finset (Fin 39) := {1,2}
  let B : Finset ℕ := {0,1}
  let R (i : ℕ) := remainingRow (0:Fin 40) (L i)
  have count : (∑ j ∈ K, Cap77Narrow.incidence B L ((0:Fin 40).succAbove j))=2 := by decide +revert +kernel
  refine ⟨count,?_⟩
  change rowProduct ({0,1,2}:Finset ℕ) R K = 1/4
  have h0 : (K ∩ R 0).card=0 := by decide +revert +kernel
  have h1 : (K ∩ R 1).card=2 := by decide +revert +kernel
  have h2 : (K ∩ R 2).card=0 := by decide +revert +kernel
  have hc : (R 1).card=2 := by decide +revert +kernel
  norm_num [rowProduct,h0,h1,h2,hc]

end
end TriangleFreeTransition.Cap77AdversaryPositive
