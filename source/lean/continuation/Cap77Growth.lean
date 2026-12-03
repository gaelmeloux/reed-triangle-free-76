import PositiveListLaw
import UpperGraphFit

namespace TriangleFreeTransition.Cap77Growth
open Finset UpperCount

/-- The extra linear term in the size is a constant charge per row after division. -/
theorem chargeFit (s : ℕ) (hs : 1 ≤ s) :
    charge 2.21978 s ≤ 0.54978 + 1.66975*w s + 0.000251*s := by
  by_cases sm : s < 8
  · interval_cases s <;> norm_num [charge,w]
  · have eight : 8 ≤ s := by omega
    have eq : charge 2.21978 s = charge growthTime s := by
      simp [charge,sm,listRemainder,show s ≠ 1 by omega]
    rw [eq]
    have cap := growthEnvelope s hs
    rw [wTail s eight] at cap ⊢
    have sr : (8:ℝ) ≤ s := by exact_mod_cast eight
    dsimp only [growthCost,growthTime] at cap
    linarith

theorem localTangent {I : Type*} [DecidableEq I] (W : Finset I)
    (L : I → Finset (Fin 40)) (pos : ∀ i ∈ W, 0 < (L i).card) :
    (1+2.21978)*40 - 1.000251*W.card -
        0.54978*(∑ i ∈ W, 1/((L i).card:ℝ)) -
        1.66975*(∑ i ∈ W, w (L i).card/((L i).card:ℝ)) ≤
      Real.exp 2.21978 * ∑ c, ∏ i ∈ W, avoidCoupon (L i) c := by
  have mean := PositiveMark.chargeMeanBound charge chargeNonneg chargeOne chargeSurvival W L
    (show 0 ≤ (2.21978:ℝ) by norm_num) pos
  simp only [Fintype.card_fin] at mean
  have row (i) (hi : i ∈ W) :
      charge 2.21978 (L i).card/((L i).card:ℝ) ≤
        0.54978*(1/((L i).card:ℝ)) + 1.66975*(w (L i).card/((L i).card:ℝ)) + 0.000251 := by
    have hp : (0:ℝ) < (L i).card := by exact_mod_cast pos i hi
    have bound := div_le_div_of_nonneg_right (chargeFit (L i).card (pos i hi)) hp.le
    apply bound.trans_eq
    field_simp
  have total := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at total
  linarith only [mean,total]

private theorem expTime : Real.exp 2.21978 ≤ 9.205306 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 2.21978/4)
    (by norm_num : (2.21978:ℝ)/4 ≤ 1) (n := 15) (by decide)
  have b : Real.exp (2.21978/4) ≤ 1.74184519 := by
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have p := pow_le_pow_left₀ (Real.exp_pos _).le b 4
  rw [←Real.exp_natCast_mul] at p
  convert p.trans (by norm_num : (1.74184519:ℝ)^4 ≤ 9.205306) using 1
  congr 1
  ring

/-- The tangent survives averaging over arbitrary distributions of positive list systems. -/
theorem averagedTangent {J I : Type*} [Fintype J] [DecidableEq I]
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (p1 : ∑ j, p j = 1)
    (W : Finset I) (L : J → I → Finset (Fin 40))
    (pos : ∀ j, ∀ i ∈ W, 0 < (L j i).card) :
    (1+2.21978)*40-1.000251*W.card-
        0.54978*(∑ j, p j*(∑ i ∈ W, 1/((L j i).card:ℝ)))-
        1.66975*(∑ j, p j*(∑ i ∈ W, w (L j i).card/((L j i).card:ℝ))) ≤
      9.205306*∑ j, p j*(∑ c, ∏ i ∈ W, avoidCoupon (L j i) c) := by
  let A (j : J) := ∑ c, ∏ i ∈ W, avoidCoupon (L j i) c
  let R (j : J) := ∑ i ∈ W, 1/((L j i).card:ℝ)
  let U (j : J) := ∑ i ∈ W, w (L j i).card/((L j i).card:ℝ)
  have per (j : J) :
      p j*((1+2.21978)*40-1.000251*W.card) - 0.54978*(p j*R j) - 1.66975*(p j*U j) ≤
        Real.exp 2.21978*(p j*A j) := by
    convert mul_le_mul_of_nonneg_left (localTangent W (L j) (pos j)) (hp j) using 1 <;>
      dsimp [A,R,U] <;> ring
  have total := sum_le_sum (s := (univ : Finset J)) (fun j _ => per j)
  simp only [sum_sub_distrib,←mul_sum,←sum_mul,p1,one_mul] at total
  have posA : 0 ≤ ∑ j, p j*A j := sum_nonneg (fun j _ => mul_nonneg (hp j)
    (sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold avoidCoupon; positivity))))
  have upper := mul_le_mul_of_nonneg_right expTime posA
  exact total.trans upper

/-- The inherited mark and reciprocal budgets at sub-full degree 76. -/
theorem growthLower {J I : Type*} [Fintype J] [DecidableEq I]
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (p1 : ∑ j, p j = 1)
    (W : Finset I) (deg : W.card ≤ 76) (L : J → I → Finset (Fin 40))
    (pos : ∀ j, ∀ i ∈ W, 0 < (L j i).card)
    (recip : ∑ j, p j*(∑ i ∈ W, 1/((L j i).card:ℝ)) ≤ 76/4.1)
    (marked : ∑ j, p j*(∑ i ∈ W, w (L j i).card/((L j i).card:ℝ)) ≤ 76*0.182/4.1) :
    4.013762 < ∑ j, p j*(∑ c, ∏ i ∈ W, avoidCoupon (L j i) c) := by
  have cmp := averagedTangent p hp p1 W L pos
  have dd : (W.card:ℝ) ≤ 76 := by exact_mod_cast deg
  linarith only [cmp,dd,recip,marked]

/-- At mark budget 0.15635 the sub-full growth now exceeds 4.1. -/
theorem growthAtTightMark {J I : Type*} [Fintype J] [DecidableEq I]
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (p1 : ∑ j, p j = 1)
    (W : Finset I) (deg : W.card ≤ 76) (L : J → I → Finset (Fin 40))
    (pos : ∀ j, ∀ i ∈ W, 0 < (L j i).card)
    (recip : ∑ j, p j*(∑ i ∈ W, 1/((L j i).card:ℝ)) ≤ 76/4.1)
    (marked : ∑ j, p j*(∑ i ∈ W, w (L j i).card/((L j i).card:ℝ)) ≤ 76*0.15635/4.1) :
    4.1 < ∑ j, p j*(∑ c, ∏ i ∈ W, avoidCoupon (L j i) c) := by
  have cmp := averagedTangent p hp p1 W L pos
  have dd : (W.card:ℝ) ≤ 76 := by exact_mod_cast deg
  linarith only [cmp,dd,recip,marked]

end TriangleFreeTransition.Cap77Growth
