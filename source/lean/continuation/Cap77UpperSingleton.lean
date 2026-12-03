import Cap77SingletonLarge
import Cap77MarkedMiss

namespace TriangleFreeTransition.Cap77UpperSingleton

open Finset UpperCount PairStar TripleStar Cap77MarkedMiss

variable {I : Type*} [DecidableEq I]

set_option maxHeartbeats 600000 in
private theorem widthData (U : Finset I) (L : I → Finset (Fin 40))
    (degree : U.card = 76) (pos : ∀ i ∈ U, 0 < (L i).card) :
    let S := Cap77SingletonLarge.singletonRows U L
    let N := U \ S
    let m : ℝ := S.card
    let r := ∑ i ∈ N, 1/((L i).card:ℝ)
    0 ≤ r ∧ ((76:ℝ) - m)/40 ≤ r ∧
      0.07575+0.00368919*m+0.001237*m*(m-1+r)+
        0.000004*m*((m-1+r)^2-(m-1)-r/2) ≤
          Cap77RebalancedGraph.price76 U (fun i => (L i).card) := by
  classical
  dsimp only
  let S := Cap77SingletonLarge.singletonRows U L
  let N := U \ S
  let m : ℝ := S.card
  let s (i : I) := (L i).card
  let x (i : I) : ℝ := 1/(s i:ℝ)
  let y (i : I) : ℝ := w (s i)/(s i:ℝ)
  let r := ∑ i ∈ N, x i
  let A := ∑ i ∈ U, x i
  let Q := ∑ i ∈ U, (x i)^2
  change 0 ≤ r ∧ ((76:ℝ)-m)/40 ≤ r ∧ _
  have sub : S ⊆ U := filter_subset ..
  have countN : (N.card:ℝ) = 76-m := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), degree]
    rfl
  have x0 (i : I) : 0 ≤ x i := by dsimp [x]; positivity
  have y0 (i : I) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have x1 (i : I) (hi : i ∈ S) : x i = 1 := by
    dsimp [x,s]; rw [(mem_filter.mp hi).2]; norm_num
  have y1 (i : I) (hi : i ∈ S) : y i = 1 := by
    dsimp [y,s]; rw [(mem_filter.mp hi).2]; norm_num [w]
  have xhalf (i : I) (hi : i ∈ N) : x i ≤ 1/2 := by
    have h := mem_sdiff.mp hi
    have ne : (L i).card ≠ 1 := fun eq => h.2 (mem_filter.mpr ⟨h.1,eq⟩)
    have hp := pos i h.1
    have h2 : (2:ℝ) ≤ s i := by exact_mod_cast (by omega : 2 ≤ (L i).card)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have lo (i : I) (hi : i ∈ N) : (1:ℝ)/40 ≤ x i := by
    have hpos : (0:ℝ) < s i := by exact_mod_cast pos i (mem_sdiff.mp hi).1
    have cap : (s i:ℝ) ≤ 40 := by exact_mod_cast (by simpa [s] using (L i).card_le_univ : s i ≤ 40)
    exact one_div_le_one_div_of_le hpos cap
  have rlo := sum_le_sum lo
  simp only [sum_const,nsmul_eq_mul,countN] at rlo
  have ar : A = m+r := by
    have hs : (∑ i ∈ S, x i) = m := by rw [sum_congr rfl x1]; simp [m]
    have eq := sum_sdiff (f:=x) sub
    rw [hs] at eq
    linarith only [eq]
  have qbound : Q ≤ m+r/2 := by
    have hs : (∑ i ∈ S, (x i)^2) = m := by
      rw [sum_congr rfl (fun i hi => by rw [x1 i hi])]
      simp [m]
    have nbound := sum_le_sum (s:=N) (fun i hi => show (x i)^2 ≤ x i/2 by
      nlinarith only [mul_nonneg (x0 i) (sub_nonneg.mpr (xhalf i hi))])
    rw [←sum_div] at nbound
    have eq := sum_sdiff (f:=fun i => (x i)^2) sub
    rw [hs] at eq
    linarith only [eq,nbound]
  have first : m ≤ Cap77NarrowBudget.first U s := by
    have hs : (∑ i ∈ S, y i) = m := by rw [sum_congr rfl y1]; simp [m]
    rw [←hs]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => y0 i
  have ax (i : I) (hi : i ∈ U) : 0 ≤ A-x i := by
    have h := single_le_sum (fun j (_ : j ∈ U) => x0 j) hi
    linarith only [h]
  have aq (i : I) (hi : i ∈ U) : 0 ≤ (A-x i)^2-Q+(x i)^2 := by
    have ha := sum_erase_add U x hi
    have hq := sum_erase_add U (fun j => (x j)^2) hi
    change (∑ x_1 ∈ U.erase i, x x_1) + x i = A at ha
    change (∑ x_1 ∈ U.erase i, (x x_1)^2) + (x i)^2 = Q at hq
    let B := U.erase i
    have sq : (∑ j ∈ B, (x j)^2) ≤ (∑ j ∈ B, x j)^2 := by
      rw [pow_two, mul_sum]
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => x0 k) hj) (x0 j)
    change (∑ j ∈ B, x j) + x i = A at ha
    change (∑ j ∈ B, (x j)^2) + (x i)^2 = Q at hq
    rw [show A-x i = ∑ j ∈ B, x j by linarith only [ha], ←hq]
    linarith only [sq]
  obtain ⟨pid,tid⟩ := Cap77WidthPlanes.orderedIdentities U s
  change pairs U w s = ∑ i ∈ U, y i*(A-x i) at pid
  change triples U w s = ∑ i ∈ U, y i*((A-x i)^2-Q+(x i)^2) at tid
  have pair : m*(m-1+r) ≤ pairs U w s := by
    rw [pid]
    calc
      _ = ∑ _ ∈ S, (m-1+r) := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ i ∈ S, y i*(A-x i) := sum_congr rfl (fun i hi => by rw [x1 i hi,y1 i hi,ar]; ring)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => mul_nonneg (y0 i) (ax i hi))
  have triple : m*((m-1+r)^2-(m-1)-r/2) ≤ triples U w s := by
    rw [tid]
    calc
      _ = ∑ _ ∈ S, ((m-1+r)^2-(m-1)-r/2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, y i*((A-x i)^2-Q+(x i)^2) := by
        apply sum_le_sum
        intro i hi
        rw [x1 i hi,y1 i hi,ar,one_mul]
        linarith only [qbound]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => mul_nonneg (y0 i) (aq i hi))
  have extra : 0 ≤ Cap77RebalancedGraph.productCharge U s := by
    unfold Cap77RebalancedGraph.productCharge
    have h : 0 ≤ ∏ i ∈ U, (1+2/(s i:ℝ)) := prod_nonneg (fun _ _ => by positivity)
    exact div_nonneg h (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  refine ⟨sum_nonneg (fun i _ => x0 i), ?_, ?_⟩
  · simpa only [div_eq_mul_inv,one_mul] using rlo
  unfold Cap77RebalancedGraph.price76 Cap77NarrowBudget.price
  change _ ≤ 0.07575+0.00368919*Cap77NarrowBudget.first U s+0.001237*pairs U w s+
    0.000004*triples U w s+Cap77RebalancedGraph.productCharge U s
  linarith only [first,pair,triple,extra]

private theorem binaryCap (U : Finset I) (L : I → Finset (Fin 40))
    (degree : U.card = 76) (cardS : (Cap77SingletonLarge.singletonRows U L).card = 24)
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (light : (∑ i ∈ U \ Cap77SingletonLarge.singletonRows U L, 1/((L i).card:ℝ)) ≤ 31/10) :
    (U.filter fun i => (L i).card = 2).card ≤ 3 := by
  let S := Cap77SingletonLarge.singletonRows U L
  let N := U \ S
  let B := U.filter fun i => (L i).card = 2
  have sub : S ⊆ U := filter_subset ..
  have bsub : B ⊆ N := by
    intro i hi
    obtain ⟨hu,hw⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hu, fun hs => by have h := (mem_filter.mp hs).2; omega⟩
  have cardN : N.card = 52 := by rw [card_sdiff_of_subset sub, degree, cardS]
  let x (i : I) : ℝ := 1/((L i).card:ℝ)
  have bloom : (∑ i ∈ B, x i) = B.card/2 := by
    calc
      _ = ∑ _ ∈ B, (1:ℝ)/2 := sum_congr rfl (fun i hi => by dsimp [x]; rw [(mem_filter.mp hi).2]; norm_num)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  have lo (i : I) (hi : i ∈ N \ B) : (1:ℝ)/40 ≤ x i := by
    have hp : (0:ℝ) < (L i).card := by exact_mod_cast pos i (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    have cap : ((L i).card:ℝ) ≤ 40 := by exact_mod_cast (by simpa using (L i).card_le_univ : (L i).card ≤ 40)
    exact one_div_le_one_div_of_le hp cap
  have sumlo := sum_le_sum lo
  have cardRest : ((N \ B).card:ℝ) = 52-B.card := by
    rw [card_sdiff_of_subset bsub,Nat.cast_sub (card_le_card bsub),cardN]; rfl
  simp only [sum_const,nsmul_eq_mul,cardRest] at sumlo
  have eq := sum_sdiff (f:=x) bsub
  rw [bloom] at eq
  change (∑ i ∈ N, x i) ≤ 31/10 at light
  have hc : (B.card:ℝ) < 4 := by linarith only [light,sumlo,eq]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hc)

private theorem remainingCard' (c : Fin 40) (A : Finset (Fin 40)) :
    (remainingRow c A).card = (A.erase c).card := by
  classical
  have eq : (remainingRow c A).image c.succAbove = A.erase c := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨c.succAbove_ne y, (mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨hne,hin⟩ := mem_erase.mp hx
      obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hin⟩,rfl⟩
  rw [←eq,card_image_of_injective _ c.succAbove_right_injective]

private theorem rowArithmetic : ∀ s t : Fin 41,
    2 ≤ s.val → 2 ≤ t.val → t.val ≤ s.val → s.val ≤ t.val+1 →
      ((min t.val 12:ℕ):ℚ)/((t.val:ℚ)-1) ≤ 15/(s.val:ℚ)-59/1000 := by
  decide +kernel

private theorem rowLoad {s t : ℕ} (st : 2 ≤ s) (tt : 2 ≤ t) (w₁ : t ≤ s)
    (w₂ : s ≤ t+1) (cap : s ≤ 40) :
    ((min t 12:ℕ):ℝ)*Cap79Mean.logCost t ≤ 15/(s:ℝ)-59/1000 := by
  have tp : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (t:ℝ)) (by linarith : 0 < (t:ℝ)-1))
  have hdiv : ((t:ℝ)/((t:ℝ)-1))-1 = 1/((t:ℝ)-1) := by
    field_simp [show (t:ℝ)-1 ≠ 0 by linarith]
    ring
  rw [hdiv] at log
  have lifted : ((min t 12:ℕ):ℝ)/((t:ℝ)-1) ≤ 15/(s:ℝ)-59/1000 := by
    have hr : ((min t 12:ℕ):ℚ)/((t:ℚ)-1) ≤ 15/(s:ℚ)-59/1000 :=
      rowArithmetic ⟨s,by omega⟩ ⟨t,by omega⟩ st tt w₁ w₂
    have hl := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at hl
    simpa only [Nat.cast_min,Nat.cast_ofNat] using hl
  have h := mul_le_mul_of_nonneg_left log (show (0:ℝ) ≤ (min t 12:ℕ) by positivity)
  have step : ((min t 12:ℕ):ℝ)*Cap79Mean.logCost t ≤ ((min t 12:ℕ):ℝ)/((t:ℝ)-1) := by
    simpa only [Cap79Mean.logCost, mul_one_div] using h
  exact step.trans lifted

private theorem smallProbability : (13:ℝ)/500 ≤ Real.exp (-(43.432:ℝ)/12) := by
  have prob := Cap79Probability.prob_spec (43.432:ℚ) 12 (by norm_num) (by decide)
  refine le_trans ?_ prob.2.2
  have num : (13:ℚ)/500 ≤ Cap79Probability.prob (43.432:ℚ) 12 := by decide +kernel
  have hl := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at hl
  exact hl

private theorem conditionalMean (U : Finset I) (L : I → Finset (Fin 40))
    (degree : U.card = 76) (cardS : (Cap77SingletonLarge.singletonRows U L).card = 24)
    (pos : ∀ i ∈ U, 0 < (L i).card) (c : Fin 40)
    (epos : ∀ i ∈ U, 0 < ((L i).erase c).card)
    (light : (∑ i ∈ U \ Cap77SingletonLarge.singletonRows U L, 1/((L i).card:ℝ)) ≤ 31/10) :
    ∃ K : Finset (Fin 39), K.card = 12 ∧
      (K.card:ℝ)*(13/500) ≤ ∑ j ∈ K, ∏ i ∈ U, avoidCoupon (remainingRow c (L i)) j := by
  classical
  let E (i : I) := remainingRow c (L i)
  let S := Cap77SingletonLarge.singletonRows U L
  let N := U \ S
  let B := U.filter fun i => (L i).card = 2
  let F := Cap79Singletons.singles U E
  let M := U \ F
  have subS : S ⊆ U := filter_subset ..
  have cardN : N.card = 52 := by rw [card_sdiff_of_subset subS,degree,cardS]
  have near (i : I) : (E i).card ≤ (L i).card ∧ (L i).card ≤ (E i).card+1 := by
    rw [show (E i).card = ((L i).erase c).card from remainingCard' c (L i)]
    have h := pred_card_le_card_erase (s := L i) (a := c)
    exact ⟨card_erase_le,by omega⟩
  have ep (i : I) (hi : i ∈ U) : 0 < (E i).card := by simpa [E,remainingCard'] using epos i hi
  have allForced : F ⊆ S ∪ B := by
    intro i hi
    obtain ⟨hu,hw⟩ := mem_filter.mp hi
    have n := near i
    have p := pos i hu
    have e : (L i).card = 1 ∨ (L i).card = 2 := by omega
    rcases e with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,e⟩)
  have cardF : F.card ≤ 27 := by
    have h := (card_le_card allForced).trans (card_union_le S B)
    have b : B.card ≤ 3 := binaryCap U L degree cardS pos light
    change S.card = 24 at cardS
    omega
  let D := F.biUnion E
  have dcap : D.card ≤ F.card := by
    calc
      _ ≤ ∑ i ∈ F, (E i).card := card_biUnion_le
      _ = ∑ _ ∈ F, 1 := sum_congr rfl fun _ hi => (mem_filter.mp hi).2
      _ = _ := by simp
  have room : 12 ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨K,subK,k⟩ := exists_subset_card_eq room
  have away (i : I) (hi : i ∈ F) (a : Fin 39) (ha : a ∈ K) : a ∉ E i := by
    intro h
    exact (mem_sdiff.mp (subK ha)).2 (mem_biUnion.mpr ⟨i,hi,h⟩)
  refine ⟨K,k,?_⟩
  have msub : M ⊆ N := by
    intro i hi
    obtain ⟨hu,hf⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hu,fun hs => hf ?_⟩
    have h1 := (mem_filter.mp hs).2
    have h2 := (near i).1
    have h3 := ep i hu
    exact mem_filter.mpr ⟨hu,by omega⟩
  let x (i : I) : ℝ := 15/((L i).card:ℝ)-59/1000
  have nx (i : I) (hi : i ∈ N) : 0 ≤ x i := by
    have p : (0:ℝ) < (L i).card := by exact_mod_cast pos i (mem_sdiff.mp hi).1
    have h : ((L i).card:ℝ) ≤ 40 := by exact_mod_cast (by simpa using (L i).card_le_univ : (L i).card ≤ 40)
    have lo := div_le_div_of_nonneg_left (show 0 ≤ (15:ℝ) by norm_num) p h
    dsimp [x]
    linarith only [lo]
  have row (i : I) (hi : i ∈ M) :
      ((min (E i).card K.card:ℕ):ℝ)*Cap79Mean.logCost (E i).card ≤ x i := by
    rw [k]
    obtain ⟨hu,hf⟩ := mem_sdiff.mp hi
    have np : (E i).card ≠ 1 := fun e => hf (mem_filter.mpr ⟨hu,e⟩)
    have p := ep i hu
    obtain ⟨n₁,n₂⟩ := near i
    exact rowLoad (by omega) (by omega) n₁ n₂ (by simpa using (L i).card_le_univ)
  have total : (∑ i ∈ M, ((min (E i).card K.card:ℕ):ℝ)*Cap79Mean.logCost (E i).card) ≤ 43.432 := by
    apply (sum_le_sum row).trans
    apply (sum_le_sum_of_subset_of_nonneg msub (fun i hi _ => nx i hi)).trans
    change (∑ i ∈ N, (15/((L i).card:ℝ)-59/1000)) ≤ _
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,cardN,div_eq_mul_inv,←mul_sum] at light ⊢
    linarith only [light]
  have geo := Cap79Mean.meanOn U E K ep away (by omega : 0 < K.card)
  dsimp only at geo
  change _ ≤ ∑ j ∈ K, ∏ i ∈ U, avoidCoupon (E i) j
  refine le_trans ?_ geo
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [k] at total ⊢
  apply smallProbability.trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (neg_le_neg total) (by positivity)

private theorem finiteBinomial (n t : ℕ) (p : ℝ) (F : ℕ → ℝ)
    (ht : t ≤ n+1) (tail : ∀ j, t ≤ j → F j = 0) :
    Cap79Prefix.binomial n p F =
      ∑ j ∈ range t, ((n.factorial/(j.factorial*(n-j).factorial):ℕ):ℝ)*p^j*(1-p)^(n-j)*F j := by
  unfold Cap79Prefix.binomial
  rw [←sum_subset (range_mono ht) (fun j _ hj => by rw [tail _ (by simpa using hj),mul_zero])]
  apply sum_congr rfl
  intro j hj
  have le : j ≤ n := by have h := mem_range.mp hj; omega
  rw [Nat.choose_eq_factorial_div_factorial le]

private theorem phiUpper : Cap79Prefix.binomial 40 (1/32) phi ≤ (15:ℝ)/16 := by
  rw [finiteBinomial 40 8 _ phi (by decide) phiTail]
  norm_num [Finset.sum_range_succ,phi,w,Nat.factorial]

private theorem shareUpper : Cap79Prefix.binomial 12 (13/500) (share w) ≤ (3:ℝ)/4 := by
  rw [finiteBinomial 12 7 _ (share w) (by decide) (fun j h => by simp [share,wTail _ (by omega : 8 ≤ j+1)])]
  norm_num [Finset.sum_range_succ,share,w,Nat.factorial]

private theorem floor24Mono {r t : ℝ} (ht : 0 ≤ t) (h : t ≤ r) :
    0.07575+0.00368919*24+0.001237*24*(23+t)+0.000004*24*((23+t)^2-23-t/2) ≤
      0.07575+0.00368919*24+0.001237*24*(23+r)+0.000004*24*((23+r)^2-23-r/2) := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 23+t by linarith) (show 23+t ≤ 23+r by linarith) 2
  linarith only [h,hsq]

private theorem mark24 (U : Finset I) (L : I → Finset (Fin 40))
    (degree : U.card = 76) (cardS : (Cap77SingletonLarge.singletonRows U L).card = 24)
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (light : (∑ i ∈ U \ Cap77SingletonLarge.singletonRows U L, 1/((L i).card:ℝ)) ≤ 31/10) :
    Cap77RebalancedGraph.Pays U L (15/16) := by
  classical
  let M := ∏ i ∈ U, ((L i).card:ℝ)
  let A := starMean U L
  let E (c : Fin 40) := ∏ i ∈ U, (((L i).erase c).card:ℝ)
  have mn : 0 ≤ M := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  unfold Cap77RebalancedGraph.Pays
  change _ ≤ M*(15/16)
  by_cases big : 5/4 ≤ A
  · have mean : (((univ : Finset (Fin 40)).card : ℝ)*(1/32)) ≤
          ∑ c ∈ (univ : Finset (Fin 40)), ∏ i ∈ U, avoidCoupon (L i) c := by
      have size : (((univ : Finset (Fin 40)).card : ℝ)*(1/32)) = 5/4 := by norm_num
      simpa only [size,starMean,avoidCoupon,A] using big
    have comp := Cap79Prefix.prefixBound U L (univ : Finset (Fin 40)) (1/32) (by norm_num)
      phi Cap77ZeroFibre.phiAntitone phiConvex mean
    have mark := sum_le_sum (s:=starChoices U L) (fun g _ => wLePhi (missCount g))
    have final := mul_le_mul_of_nonneg_left phiUpper mn
    exact mark.trans (comp.trans (by simpa using final))
  · have cond (c : Fin 40) :
      (∑ g ∈ starChoices U (fun i => remainingRow c (L i)), share w (missCount g)) ≤ E c*(3/4) := by
      by_cases good : ∀ i ∈ U, 0 < ((L i).erase c).card
      · obtain ⟨K,hK,mean⟩ := conditionalMean U L degree cardS pos c good light
        have comp := Cap79Prefix.prefixBound U (fun i => remainingRow c (L i)) K (13/500)
          (by norm_num) (share w) inheritedShape.1 inheritedShape.2 mean
        simp only [remainingCard',hK] at comp
        exact comp.trans (mul_le_mul_of_nonneg_left shareUpper (prod_nonneg fun _ _ => Nat.cast_nonneg _))
      · push Not at good
        obtain ⟨i,hi,hzero⟩ := good
        have hz : ((L i).erase c).card = 0 := by omega
        have he : remainingRow c (L i) = ∅ := card_eq_zero.mp (by rw [remainingCard',hz])
        have no : starChoices U (fun j => remainingRow c (L j)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro g hg
          have h := Fintype.mem_piFinset.mp hg (⟨i,hi⟩ : U)
          change g ⟨i,hi⟩ ∈ remainingRow c (L i) at h
          simp [he] at h
        have noE : E c = 0 := by
          unfold E
          exact prod_eq_zero hi (by simp [hz])
        simp [no,noE]
    have mass (c : Fin 40) : E c = M*(∏ i ∈ U, avoidCoupon (L i) c) := by
      unfold M E
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      unfold avoidCoupon
      have ne : ((L i).card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i hi).ne'
      field_simp [ne]
    rw [markedRemaining U L w (by rfl)]
    calc
      _ ≤ ∑ c : Fin 40, E c*(3/4) := sum_le_sum fun c _ => cond c
      _ = M*(A*(3/4)) := by
        rw [←sum_mul]
        simp_rw [mass,←mul_sum]
        exact mul_assoc M A (3/4)
      _ ≤ M*(15/16) := mul_le_mul_of_nonneg_left (by linarith only [not_le.mp big]) mn

set_option maxRecDepth 4096 in
/-- At local degree 76 the original full price pays every fibre with exactly 24
singleton rows, with all possible repetitions and overlaps. -/
theorem rawTwentyFour (U : Finset I) (degree : U.card = 76) (L : I → Finset (Fin 40))
    (cardS : (Cap77SingletonLarge.singletonRows U L).card = 24) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) := by
  classical
  by_cases pos : ∀ i ∈ U, 0 < (L i).card
  swap
  · exact Cap77RebalancedGraph.emptyPays U L _ pos
  let r := ∑ i ∈ U \ Cap77SingletonLarge.singletonRows U L, 1/((L i).card:ℝ)
  obtain ⟨_,lo,floor⟩ := widthData U L degree pos
  simp only [cardS,Nat.cast_ofNat] at lo floor
  change (76-24)/40 ≤ r at lo
  change 0.07575+0.00368919*24+0.001237*24*(24-1+r)+0.000004*24*((24-1+r)^2-(24-1)-r/2) ≤ _ at floor
  let F (t : ℝ) : ℝ :=
    0.07575+0.00368919*24+0.001237*24*(23+t)+0.000004*24*((23+t)^2-23-t/2)
  have floor' : F r ≤ Cap77RebalancedGraph.price76 U (fun i => (L i).card) := by
    simpa only [show (24:ℝ)-1=23 by norm_num] using floor
  have pLow : (15:ℝ)/16 ≤ F ((76-24)/40) := by norm_num [F]
  have pHigh : (1:ℝ) ≤ F (31/10) := by norm_num [F]
  have mono {t : ℝ} (t0 : 0 ≤ t) (h : t ≤ r) : F t ≤ F r := floor24Mono t0 h
  have mass : 0 ≤ ∏ i ∈ U, ((L i).card:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  by_cases light : r ≤ 31/10
  · have mark := mark24 U L degree cardS pos light
    have payment := (pLow.trans (mono (by norm_num) lo)).trans floor'
    unfold Cap77RebalancedGraph.Pays at mark ⊢
    exact mark.trans (mul_le_mul_of_nonneg_left payment mass)
  · have payment := (pHigh.trans (mono (by norm_num) (not_le.mp light).le)).trans floor'
    unfold Cap77RebalancedGraph.Pays
    have count : (starChoices U L).card = ∏ i ∈ U, (L i).card := by
      rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun j => (L j).card)]
    calc
      _ ≤ ∑ _ ∈ starChoices U L, (1:ℝ) := sum_le_sum fun g _ => wLeOne (missCount g)
      _ = (∏ i ∈ U, ((L i).card:ℝ))*1 := by rw [sum_const,nsmul_eq_mul,count,Nat.cast_prod]
      _ ≤ _ := mul_le_mul_of_nonneg_left payment mass

end TriangleFreeTransition.Cap77UpperSingleton
