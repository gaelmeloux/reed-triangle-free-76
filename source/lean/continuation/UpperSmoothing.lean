import UpperBinomialBase
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace TriangleFreeTransition.UpperBinomial

open Finset

private theorem permBernoulli {s t : List ℝ} (h : s.Perm t) (φ : ℕ → ℝ) (k : ℕ) :
    bernoulli s φ k = bernoulli t φ k := by
  induction h generalizing k with
  | nil => rfl
  | cons x h ih => simp only [bernoulli, ih]
  | swap x y l => simp only [bernoulli]; ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ k).trans (ih₂ k)

private theorem bernSecond (p : List ℝ) (φ : ℕ → ℝ)
    (hφ : Monotone fun k => φ (k+1) - φ k)
    (h0 : ∀ a ∈ p, 0 ≤ a) (h1 : ∀ a ∈ p, a ≤ 1) (k : ℕ) :
    0 ≤ bernoulli p φ (k+2) - 2 * bernoulli p φ (k+1) + bernoulli p φ k := by
  induction p generalizing k with
  | nil =>
    have h := hφ (Nat.le_succ k)
    dsimp [bernoulli] at h ⊢
    linarith
  | cons a l ih =>
    have hi := ih (fun b hb => h0 _ (List.mem_cons_of_mem _ hb))
      (fun b hb => h1 _ (List.mem_cons_of_mem _ hb))
    have hA := mul_nonneg (sub_nonneg.mpr (h1 a (by simp))) (hi k)
    have hB := mul_nonneg (h0 a (by simp)) (hi (k+1))
    simp only [bernoulli]
    linarith only [hA,hB]

/-- Setting the first coordinate to a mean lying between the two parameters,
while keeping their sum, increases every discretely convex test. -/
private theorem smoothTwo (a b μ : ℝ) (p : List ℝ) (φ : ℕ → ℝ) (k : ℕ)
    (hφ : Monotone fun k => φ (k+1) - φ k)
    (h0 : ∀ a ∈ p, 0 ≤ a) (h1 : ∀ a ∈ p, a ≤ 1)
    (between : (a ≤ μ ∧ μ ≤ b) ∨ (b ≤ μ ∧ μ ≤ a)) :
    bernoulli (a::b::p) φ k ≤ bernoulli (μ::(a+b-μ)::p) φ k := by
  have prod : 0 ≤ (μ-a) * (b-μ) := by
    rcases between with h|h
    · exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.2]) (by linarith [h.1])
  have gap := mul_nonneg prod (bernSecond p φ hφ h0 h1 k)
  simp only [bernoulli]
  linarith only [gap]

private theorem sumBounds (p : List ℝ) (μ : ℝ) :
    ((∀ a ∈ p, a ≤ μ) → p.sum ≤ (p.length : ℝ)*μ) ∧
    ((∀ a ∈ p, μ ≤ a) → (p.length : ℝ)*μ ≤ p.sum) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    constructor <;> intro h
    · have ht := ih.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := h a (by simp)
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · have ht := ih.2 (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := h a (by simp)
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private theorem opposite (a μ : ℝ) (p : List ℝ) (h : a ≠ μ)
    (hs : a + p.sum = ((p.length : ℝ)+1)*μ) :
    ∃ b ∈ p, (a ≤ μ ∧ μ ≤ b) ∨ (b ≤ μ ∧ μ ≤ a) := by
  rcases lt_or_gt_of_ne h with ha|ha
  · by_contra! no
    have ht := (sumBounds p μ).1 (fun b hb => by
      by_contra! h'
      exact ((no b hb).1 ha.le).not_ge h'.le)
    linarith
  · by_contra! no
    have ht := (sumBounds p μ).2 (fun b hb => by
      by_contra! h'
      exact ((no b hb).2 h'.le).not_ge ha.le)
    linarith

private theorem smoothToMean (n : ℕ) (p : List ℝ) (φ : ℕ → ℝ) (μ : ℝ)
    (hφ : Monotone fun k => φ (k+1) - φ k)
    (h0 : ∀ a ∈ p, 0 ≤ a) (h1 : ∀ a ∈ p, a ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlen : p.length = n)
    (hs : p.sum = (n : ℝ)*μ) (k : ℕ) :
    bernoulli p φ k ≤ bernoulli (List.replicate n μ) φ k := by
  induction n generalizing p k with
  | zero => simp [List.length_eq_zero_iff.mp hlen]
  | succ n ih =>
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_length_pos (show 0 < p.length by omega)
    have len : l.length = n := by simpa using hlen
    have sum : a + l.sum = ((l.length : ℝ)+1)*μ := by simpa [len] using hs
    rw [List.replicate_succ]
    by_cases eq : a=μ
    · subst a
      have l0 : ∀ b ∈ l, 0 ≤ b := fun b hb => h0 _ (List.mem_cons_of_mem _ hb)
      have l1 : ∀ b ∈ l, b ≤ 1 := fun b hb => h1 _ (List.mem_cons_of_mem _ hb)
      have ls : l.sum = (n:ℝ)*μ := by rw [len] at sum; linarith
      have H := ih l l0 l1 len ls
      exact add_le_add (mul_le_mul_of_nonneg_left (H k) (sub_nonneg.mpr hμ1))
        (mul_le_mul_of_nonneg_left (H (k+1)) hμ0)
    · obtain ⟨b,hb,bet⟩ := opposite a μ l eq sum
      obtain ⟨u,v,huv⟩ := List.mem_iff_append.mp hb
      have perm : l.Perm (b::(u++v)) := huv ▸ List.perm_middle
      let r := u ++ v
      have l0 (c) (hc : c ∈ r) : 0 ≤ c :=
        h0 _ (List.mem_cons_of_mem _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ hc)))
      have l1 (c) (hc : c ∈ r) : c ≤ 1 :=
        h1 _ (List.mem_cons_of_mem _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ hc)))
      have a0 := h0 a (by simp)
      have a1 := h1 a (by simp)
      have b0 := h0 b (List.mem_cons_of_mem _ hb)
      have b1 := h1 b (List.mem_cons_of_mem _ hb)
      have c0 : 0 ≤ a+b-μ := by rcases bet with h|h <;> linarith [h.1,h.2]
      have c1 : a+b-μ ≤ 1 := by rcases bet with h|h <;> linarith [h.1,h.2]
      have g0 (c) (hc : c ∈ (a+b-μ)::r) : 0 ≤ c := by
        rcases List.mem_cons.mp hc with rfl|hh
        · exact c0
        · exact l0 _ hh
      have g1 (c) (hc : c ∈ (a+b-μ)::r) : c ≤ 1 := by
        rcases List.mem_cons.mp hc with rfl|hh
        · exact c1
        · exact l1 _ hh
      have gl : ((a+b-μ)::r).length = n := by
        simpa [r] using perm.length_eq.symm.trans len
      have gs : ((a+b-μ)::r).sum = (n:ℝ)*μ := by
        have ps : l.sum = b+r.sum := perm.sum_eq
        rw [len,ps] at sum
        simp only [List.sum_cons]
        linarith
      have H := ih _ g0 g1 gl gs
      calc
        _ = bernoulli (a::b::r) φ k := permBernoulli (perm.cons a) φ k
        _ ≤ bernoulli (μ::(a+b-μ)::r) φ k := smoothTwo a b μ r φ k hφ l0 l1 bet
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (H k) (sub_nonneg.mpr hμ1))
          (mul_le_mul_of_nonneg_left (H (k+1)) hμ0)

private theorem equalPowerset (n : ℕ) (φ : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    bernoulli (List.replicate n μ) φ k =
      ∑ S ∈ (range n).powerset, μ^S.card * (1-μ)^(n-S.card) * φ (k+S.card) := by
  induction n generalizing k with
  | zero => simp [bernoulli]
  | succ n ih =>
    rw [List.replicate_succ, bernoulli, ih k, ih (k+1), mul_sum, mul_sum]
    rw [range_add_one, sum_powerset_insert (show n ∉ range n from notMem_range_self)]
    congr 1
    · refine sum_congr rfl (fun S hS => ?_)
      have card : S.card ≤ n := by simpa using card_le_card (mem_powerset.mp hS)
      rw [show n+1-S.card = (n-S.card)+1 by omega, pow_succ]
      ring
    · refine sum_congr rfl (fun S hS => ?_)
      have fresh : n ∉ S := notMem_mono (mem_powerset.mp hS) (show n ∉ range n from notMem_range_self)
      rw [card_insert_of_notMem fresh, Nat.add_sub_add_right, pow_succ]
      rw [show k+1+S.card = k+(S.card+1) by omega]
      ring

/-- Hoeffding's convex comparison for a finite sum of independent Bernoullis,
including parameters equal to zero or one. -/
theorem bernoulli_le_binomial (p : List ℝ) (φ : ℕ → ℝ) (μ : ℝ)
    (hφ : Monotone (fun k => φ (k+1)-φ k))
    (h0 : ∀ a ∈ p, 0 ≤ a) (h1 : ∀ a ∈ p, a ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hs : p.sum = (p.length : ℝ)*μ) :
    bernoulli p φ 0 ≤ ∑ j ∈ range (p.length+1),
      (p.length.choose j : ℝ)*μ^j*(1-μ)^(p.length-j)*φ j := by
  apply (smoothToMean p.length p φ μ hφ h0 h1 hμ0 hμ1 rfl hs 0).trans
  apply le_of_eq
  rw [equalPowerset]
  simp only [Nat.zero_add]
  rw [sum_powerset_apply_card (fun j => μ^j*(1-μ)^(p.length-j)*φ j), card_range]
  simp only [nsmul_eq_mul]
  apply sum_congr rfl
  intros
  ring

end TriangleFreeTransition.UpperBinomial
