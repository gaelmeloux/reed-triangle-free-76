import Cap79Singletons

namespace TriangleFreeTransition.Cap79Mean
open Finset Cap79Singletons
variable {I : Type*} [DecidableEq I] {q : ℕ}

/-- Load on a single tracked label from a row of size `s`. -/
noncomputable def logCost (s : ℕ) : ℝ := Real.log ((s:ℝ)/((s:ℝ)-1))

private theorem logCost_nonneg (s : ℕ) (hs : 2 ≤ s) : 0 ≤ logCost s := by
  have h : (2:ℝ) ≤ s := by exact_mod_cast hs
  exact Real.log_nonneg ((one_le_div₀ (by linarith)).mpr (by linarith))

/-- The true conditional coupon mean on `K`, including projected draws outside `K`. -/
theorem meanOn (W : Finset I) (L : I → Finset (Fin q)) (K : Finset (Fin q))
    (pos : ∀ i ∈ W, 0 < (L i).card)
    (away : ∀ i ∈ singles W L, ∀ c ∈ K, c ∉ L i) (hK : 0 < K.card) :
    let load := ∑ i ∈ W \ singles W L, ((min (L i).card K.card:ℕ):ℝ)*logCost (L i).card
    (K.card:ℝ)*Real.exp (-load/K.card) ≤ ∑ c ∈ K, ∏ i ∈ W, avoidCoupon (L i) c := by
  classical
  let N := W \ singles W L
  let price (i : I) (c : Fin q) : ℝ := if c ∈ L i then logCost (L i).card else 0
  let load := ∑ i ∈ N, ((min (L i).card K.card:ℕ):ℝ)*logCost (L i).card
  let t := load/K.card
  have kp : 0 < (K.card:ℝ) := by exact_mod_cast hK
  have ht : t*K.card = load := div_mul_cancel₀ _ kp.ne'
  have one (c : Fin q) (hc : c ∈ K) :
      1+t-(∑ i ∈ W, price i c) ≤ Real.exp t * (∏ i ∈ W, avoidCoupon (L i) c) := by
    have row (i) (hi : i ∈ W) : Real.exp (-price i c) = avoidCoupon (L i) c := by
      have hs := pos i hi
      by_cases member : c ∈ L i
      · have ns : 2 ≤ (L i).card := by
          by_contra! sm
          exact away i (mem_filter.mpr ⟨hi,by omega⟩) c hc member
        have two : (2:ℝ) ≤ (L i).card := by exact_mod_cast ns
        simp only [price,member,ite_true,logCost,Real.exp_neg,avoidCoupon,card_erase_of_mem member,
            Nat.cast_sub (by omega : 1 ≤ (L i).card),Nat.cast_one]
        rw [Real.exp_log (div_pos (by positivity) (by linarith))]
        exact inv_div ..
      · simp [price,member,avoidCoupon,Nat.cast_ne_zero.mpr hs.ne']
    have muls := prod_congr (s₁:=W) (s₂:=W) rfl row
    rw [←Real.exp_sum,sum_neg_distrib] at muls
    rw [←muls,←Real.exp_add]
    linarith only [Real.add_one_le_exp (t+ -(∑ i ∈ W, price i c))]
  have cut : (∑ i ∈ W, ∑ c ∈ K, price i c) = ∑ i ∈ N, ∑ c ∈ K, price i c := by
    refine (sum_subset (sdiff_subset : N ⊆ W) ?_).symm
    intro i hi hn
    have hsi : i ∈ singles W L := by simpa [N,hi] using hn
    exact sum_eq_zero (fun c hc => by simp [price,away i hsi c hc])
  have cap : (∑ i ∈ N, ∑ c ∈ K, price i c) ≤ load := by
    apply sum_le_sum
    intro i hi
    have size : 2 ≤ (L i).card := by
      obtain ⟨inW,ns⟩ := mem_sdiff.mp hi
      have ne : (L i).card ≠ 1 := fun e => ns (mem_filter.mpr ⟨inW,e⟩)
      have positive := pos i inW
      omega
    have bd : (K ∩ L i).card ≤ min (L i).card K.card := le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)
    simpa [price,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (show ((K ∩ L i).card:ℝ) ≤ (min (L i).card K.card:ℕ) by exact_mod_cast bd) (logCost_nonneg _ size)
  have total := sum_le_sum one
  rw [sum_sub_distrib,sum_comm,cut,←mul_sum] at total
  simp only [sum_const,nsmul_eq_mul] at total
  have p : (K.card:ℝ) ≤ Real.exp t * (∑ c ∈ K, ∏ i ∈ W, avoidCoupon (L i) c) := by nlinarith only [total,cap,ht]
  change (K.card:ℝ)*Real.exp (-load/K.card) ≤ _
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

end TriangleFreeTransition.Cap79Mean
