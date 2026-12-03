import Cap77ZeroFibre
import Cap77WidthChart
import Cap77WidthChartLogs
import Cap77WidthMeasure
import Cap77WidthPrice

namespace TriangleFreeTransition.Cap77ZeroChart
open Finset Cap77WidthChart Cap77ZeroFibre Cap79Prefix UpperCount

private theorem castTaylor (c : ℚ) :
    (taylor c : ℝ) =
      let x := (c:ℝ)/10240
      1-x+x^2/2-x^3/6+x^4/24-x^5/120 := by
  unfold taylor
  push_cast
  rfl

/-- The downward-rounded probability of a reached leaf is below the exact
success probability at every log-cost coordinate in the leaf. -/
theorem leafProbability (b : Box) (v : Witness) (c : ℝ) (cn : 0 ≤ c) (high : c ≤ b.ch)
    (tn : 0 ≤ taylor b.ch) (cut : 39*prob v ≤ 40*(taylor b.ch)^256) :
    (prob v:ℝ) ≤ 40*Real.exp (-c/40)/39 := by
  have poly : (0:ℝ) ≤ (taylor b.ch:ℝ) := by exact_mod_cast tn
  have geom := Cap77WidthPlanes.geometricLower (b.ch:ℝ) (cn.trans high)
  dsimp only at geom
  rw [←castTaylor,max_eq_right poly] at geom
  have order := Real.exp_le_exp.mpr (show -(b.ch:ℝ)/40 ≤ -c/40 by linarith only [high])
  have scaled := mul_le_mul_of_nonneg_left (geom.trans order) (by norm_num : (0:ℝ) ≤ 40)
  have tick : (39:ℝ)*(prob v:ℝ) ≤ 40*(taylor b.ch:ℝ)^256 := by exact_mod_cast cut
  linarith only [tick,scaled]

private theorem successUpper (c : ℝ) (floor : 76 ≤ c) : 40*Real.exp (-c/40)/39 ≤ 1 := by
  have expLow : 2 ≤ Real.exp (c/40) := by linarith only [floor,Real.add_one_le_exp (c/40)]
  have surv : Real.exp (-c/40) ≤ 1/2 := by
    rw [neg_div,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) expLow
  linarith only [surv]

/-- The certified 668-leaf tree pays every degree-76 histogram of widths 2 through 40. -/
theorem scalar76 (I : Type*) [DecidableEq I] : ScalarLaw I := by
  intro U s degree valid
  have box := initialBounds U s degree valid
  obtain ⟨b,v,path,inside,vrange,taylorPos,tick,bern,paid⟩ :=
    oneRetained box.1 box.2.1 box.2.2.1 box.2.2.2
  have geom := rootProduct_eq_exp U s (fun i hi => (valid i hi).1)
  have pn : (0:ℝ) ≤ (prob v:ℝ) := by
    exact_mod_cast (show 0 ≤ prob v by unfold prob; positivity)
  have probLower := leafProbability b v (widthCost U s) (by linarith only [box.2.2.1])
    inside.2.2.2 taylorPos tick
  have mono := binomialAntitone 39 phi phiAntitone pn probLower (successUpper _ box.2.2.1)
  have castBern : (bernstein v:ℝ) ≤ (upper v:ℝ) := by exact_mod_cast bern
  rw [Cap77WidthMeasure.bernstein_eq_of_prob v vrange] at castBern
  have money := Cap77WidthPrice.leafPrice U s degree valid path inside paid
    (fun _ h => rowLogs h) normLog (tangentLog path)
  have product : (0.0005:ℝ)*((∏ i ∈ U, (1+2/(s i:ℝ)))/(61/41)^76) =
      Cap77RebalancedGraph.productCharge U s := by
    unfold Cap77RebalancedGraph.productCharge
    ring
  rw [product] at money
  rw [geom]
  exact mono.trans (castBern.trans money)

/-- Unconditional raw-list inequality for 76 positive nonsingleton rows.
The exact multiplicative filling count and all colour overlaps are retained. -/
theorem rawZero76 {I : Type*} [DecidableEq I] (U : Finset I) (degree : U.card = 76)
    (L : I → Finset (Fin 40)) (widths : ∀ i ∈ U, 2 ≤ (L i).card) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) :=
  Cap77ZeroFibre.rawZero76 (scalar76 I) U degree L widths

/-- The same raw inequality on every zero-singleton fibre, including lists of
width zero whose filling multiplicity vanishes. -/
theorem rawNoSingletons76 {I : Type*} [DecidableEq I] (U : Finset I) (degree : U.card = 76)
    (L : I → Finset (Fin 40)) (noSingle : ∀ i ∈ U, (L i).card ≠ 1) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) := by
  by_cases pos : ∀ i ∈ U, 0 < (L i).card
  · apply rawZero76 U degree L
    intro i hi
    have p := pos i hi
    have h := noSingle i hi
    omega
  exact Cap77RebalancedGraph.emptyPays U L _ pos

/-- The local price assumption at degree 76 restricted to an actually occurring singleton. -/
def SingletonLaw (I : Type*) [DecidableEq I] : Prop :=
  ∀ (U : Finset I), U.card = 76 → ∀ L : I → Finset (Fin 40),
    (∀ i ∈ U, 0 < (L i).card) → (∃ i ∈ U, (L i).card = 1) →
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card))

/-- Triangle-free degree-77 colouring follows from the degree-at-most-75 and
degree-76 positive-singleton prices alone. -/
theorem cap77OfLowAndSingleton {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (cap : ∀ v, G.degree v ≤ 77)
    (low : Cap77RebalancedGraph.LowLaw V) (singleton : SingletonLaw V) : G.Colorable 40 := by
  apply Cap77RebalancedGraph.cap77OfSplitPrice G tri cap low
  intro U degree L pos
  by_cases occurs : ∃ i ∈ U, (L i).card = 1
  · exact singleton U degree L pos occurs
  exact rawNoSingletons76 U degree L (fun i hi h => occurs ⟨i,hi,h⟩)

end TriangleFreeTransition.Cap77ZeroChart
