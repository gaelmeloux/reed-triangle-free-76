import Cap79Mean
import Cap79Peel

namespace TriangleFreeTransition.Cap79Tracked
open Finset UpperCount Cap79Mean Cap79Prefix Cap79Suffix Cap79Singletons
variable {I : Type*} [DecidableEq I] {q : ℕ}

/-- The least decreasing majorant of the original small-list mark. -/
noncomputable def wMono (k : ℕ) : ℝ := if k = 0 then 1 else w k

theorem wMono_anti : Antitone wMono := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases small : k < 8
  · interval_cases k <;> norm_num [wMono,w]
  · simp [wMono,wTail _ (by omega : 8 ≤ k+1),wTail _ (by omega : 8 ≤ k),show k ≠ 0 by omega]

theorem w_le_wMono (k : ℕ) : w k ≤ wMono k := by
  by_cases hz : k = 0 <;> simp [wMono,hz,w]

theorem iterAntitone (v h : ℕ) : Antitone ((step v)^[h] wMono) := by
  induction h with
  | zero => exact wMono_anti
  | succ h ih => rw [Function.iterate_succ_apply']; exact stepAntitone v ih

/-- Constant extension of a finite majorant controls arbitrarily many misses. -/
theorem flatMajor (n h v : ℕ) (ψ : ℕ → ℝ) (flat : ∀ k, n ≤ k → ψ k = ψ n)
    (below : ∀ k ≤ n, ((step v)^[h] wMono) k ≤ ψ k) : ∀ k, ((step v)^[h] wMono) k ≤ ψ k := by
  intro k
  rcases le_total k n with hkn | hnk
  · exact below k hkn
  · rw [flat k hnk]
    exact (iterAntitone v h hnk).trans (below n le_rfl)

/-- Put aside selected rows, expose the prefix, and compare its conditional
mean on the retained labels. The suffix size and the palette size are arbitrary. -/
theorem tracked (W S : Finset I) (L : I → Finset (Fin q)) (sub : S ⊆ W)
    (pos : ∀ i ∈ W, 0 < (L i).card) (K : Finset (Fin q)) (hK : 0 < K.card)
    (away : ∀ i ∈ singles W L, ∀ c ∈ K, c ∉ L i) (v : ℕ) (hv : 0 < v)
    (large : ∀ i ∈ S, v ≤ (L i).card)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (survival : p ≤ Real.exp (-(∑ i ∈ (W \ singles W L) \ S,
      ((min (L i).card K.card:ℕ):ℝ)*logCost (L i).card)/K.card))
    (ψ : ℕ → ℝ) (anti : Antitone ψ) (conv : Monotone (fun k => ψ (k+1)-ψ k))
    (major : ∀ k ≤ q, ((step v)^[S.card] wMono) k ≤ ψ k) :
    (∑ h ∈ starChoices W L, w (missCount h)) ≤
      (∏ i ∈ W, ((L i).card:ℝ))*binomial K.card p ψ := by
  classical
  let P := W \ S
  have sets : P \ singles P L = (W \ singles W L) \ S := by
    ext i
    simp [P,singles]
    tauto
  have kept (i) (hi : i ∈ singles P L) := away i (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have mean := meanOn P L K (fun i hi => pos i (mem_sdiff.mp hi).1) kept hK
  dsimp only at mean
  rw [sets] at mean
  have prob := (mul_le_mul_of_nonneg_left survival (Nat.cast_nonneg _)).trans mean
  have preEst := prefixBound P L K p hp ψ anti conv prob
  have suffix := Cap79Peel.peel P S L v hv disjoint_sdiff_self_left large wMono_anti
  have unionEq : S ∪ P = W := union_sdiff_of_subset sub
  let obs (B : Finset I) := ∑ f ∈ starChoices B L, wMono (missCount f)
  change obs (S ∪ P) ≤ _ at suffix
  rw [unionEq] at suffix
  have nprod (B : Finset I) : 0 ≤ ∏ i ∈ B, ((L i).card:ℝ) :=
    prod_nonneg (fun i _ => Nat.cast_nonneg _)
  have lower := sum_le_sum (s:=starChoices W L) (fun f _ => w_le_wMono (missCount f))
  have upper := sum_le_sum (s:=starChoices P L) (fun f _ => major (missCount f)
    (by simpa only [missCount,Fintype.card_fin] using (card_le_univ (univ \ univ.image f))))
  have bound := lower.trans (suffix.trans (mul_le_mul_of_nonneg_left (upper.trans preEst) (nprod S)))
  rw [←mul_assoc,mul_comm (∏ i ∈ S, ((L i).card:ℝ)),prod_sdiff (f:=fun i => ((L i).card:ℝ)) sub] at bound
  exact bound

end TriangleFreeTransition.Cap79Tracked
