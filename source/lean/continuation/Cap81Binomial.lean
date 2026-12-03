import UpperBinomial
import UpperCount

namespace TriangleFreeTransition.Cap81Binomial
open Finset UpperBinomial UpperCount

def rationalPhi : ℕ → ℚ
  | 0 => 1.866116 | 1 => 1 | 2 => 0.133884 | 3 => 0.059219
  | 4 => 0.031221 | 5 => 0.016503 | 6 => 0.007420 | 7 => 0.002358 | _ => 0

private def choose42 : ℕ → ℕ
  | 0 => 1 | 1 => 42 | 2 => 861 | 3 => 11480 | 4 => 111930
  | 5 => 850668 | 6 => 5245786 | 7 => 26978328 | _ => 0

private theorem choose42_eq (j : ℕ) (hj : j < 8) : choose42 j = Nat.choose 42 j := by
  interval_cases j <;> decide +kernel

/-- Value of the 42-coordinate convex comparison at the indicated coupon mean. -/
def mass (a : ℚ) : ℚ :=
  let p := a/42
  ∑ j ∈ range 8, (choose42 j : ℚ)*p^j*(1-p)^(42-j)*rationalPhi j

private theorem binomial_eq (n : ℕ) (φ : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    UpperBinomial.bernoulli (List.replicate n p) φ k =
      ∑ j ∈ range (n+1), (n.choose j : ℝ)*p^j*(1-p)^(n-j)*φ (k+j) := by
  have expansion (n k : ℕ) :
      UpperBinomial.bernoulli (List.replicate n p) φ k =
        ∑ S ∈ (range n).powerset, p^S.card*(1-p)^(n-S.card)*φ (k+S.card) := by
    induction n generalizing k with
    | zero => simp [UpperBinomial.bernoulli]
    | succ n ih =>
      rw [List.replicate_succ,UpperBinomial.bernoulli,ih k,ih (k+1),mul_sum,mul_sum]
      rw [range_add_one,sum_powerset_insert (show n ∉ range n from notMem_range_self)]
      congr 1
      · apply sum_congr rfl
        intro S hS
        have card : S.card ≤ n := by simpa using card_le_card (mem_powerset.mp hS)
        rw [show n+1-S.card = (n-S.card)+1 by omega,pow_succ]
        ring
      · apply sum_congr rfl
        intro S hS
        have fresh : n ∉ S := notMem_mono (mem_powerset.mp hS) (show n ∉ range n from notMem_range_self)
        rw [card_insert_of_notMem fresh,Nat.add_sub_add_right,pow_succ]
        rw [show k+1+S.card = k+(S.card+1) by omega]
        ring
  rw [expansion,sum_powerset_apply_card (fun j => p^j*(1-p)^(n-j)*φ (k+j)),card_range]
  simp only [nsmul_eq_mul,mul_assoc]

private theorem mixAnti (n : ℕ) (φ : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hφ : Antitone φ) : Antitone (UpperBinomial.bernoulli (List.replicate n p) φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih =>
    intro x y h
    simp only [List.replicate_succ,UpperBinomial.bernoulli]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ h)) hp)

private theorem probAnti (n : ℕ) (φ : ℕ → ℝ) (lo hi : ℝ) (h0 : 0 ≤ lo)
    (hs : lo ≤ hi) (h1 : hi ≤ 1) (hφ : Antitone φ) (k : ℕ) :
    UpperBinomial.bernoulli (List.replicate n hi) φ k ≤ UpperBinomial.bernoulli (List.replicate n lo) φ k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [List.replicate_succ,UpperBinomial.bernoulli]
    have cmp := add_le_add (mul_le_mul_of_nonneg_left (ih k) (by linarith : 0 ≤ 1-hi))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (h0.trans hs))
    have slope := mixAnti n φ lo h0 (hs.trans h1) hφ (Nat.le_succ k)
    linarith only [cmp,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr slope)]

private theorem phiAnti : Antitone phi := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases small : n < 8
  · interval_cases n <;> norm_num [phi,w]
  · simp [phiTail _ (show 8 ≤ n by omega),phiTail _ (show 8 ≤ n+1 by omega)]

private theorem mass_eq (a : ℚ) :
    UpperBinomial.bernoulli (List.replicate 42 ((a:ℝ)/42)) phi 0 = (mass a : ℝ) := by
  rw [binomial_eq]
  simp only [Nat.zero_add]
  rw [←sum_subset (s₁ := range 8) (s₂ := range (42+1)) (by decide)]
  · unfold mass
    push_cast
    apply sum_congr rfl
    intro j hj
    have hj' : j < 8 := mem_range.mp hj
    have e : phi j = (rationalPhi j : ℝ) := by
      interval_cases j <;> norm_num [phi,w,rationalPhi]
    rw [e,choose42_eq _ hj']
  · intro i _ hi
    rw [phiTail i (by simpa using hi),mul_zero]

variable {I : Type*} [DecidableEq I]

/-- Any certified rational lower bound on the conditional mean bounds the entire mark. -/
theorem upperAt (W : Finset I) (L : I → Finset (Fin 42)) (a : ℚ) (ha : 0 ≤ a)
    (bound : (a:ℝ) ≤ ∑ c, ∏ i ∈ W, avoidCoupon (L i) c) :
    (∑ g ∈ starChoices W L, w (missCount g)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*(mass a : ℝ) := by
  classical
  let A := ∑ c, ∏ i ∈ W, avoidCoupon (L i) c
  have coord (i : I) (c : Fin 42) : 0 ≤ avoidCoupon (L i) c ∧ avoidCoupon (L i) c ≤ 1 := by
    unfold avoidCoupon
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card (erase_subset c (L i))) (Nat.cast_nonneg _)⟩
  have hmax : A ≤ 42 := (sum_le_sum (s:=univ) (g:=fun _ : Fin 42 => (1:ℝ))
      (fun c _ => prod_le_one₀ (fun i _ => (coord i c).1) (fun i _ => (coord i c).2))).trans (by norm_num)
  have h0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have mono := probAnti 42 phi ((a:ℝ)/42) (A/42) (by positivity) (by linarith only [bound])
    (by linarith only [hmax]) phiAnti 0
  rw [mass_eq,binomial_eq] at mono
  simp only [Nat.zero_add] at mono
  have major := sum_le_sum (s:=starChoices W L) (fun g _ => wLePhi (missCount g))
  exact major.trans ((starConvex W L phi phiConvex (by decide)).trans
    (mul_le_mul_of_nonneg_left mono (prod_nonneg (fun _ _ => Nat.cast_nonneg _))))

end TriangleFreeTransition.Cap81Binomial
