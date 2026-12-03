import Cap76Even
import Cap77PositiveResidual22
import Cap79
import Cap81Triples
import Cap83DualApplication

namespace TriangleFreeTransition.Audit

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem reedFrom78 (tri : G.CliqueFree 3) (hd : 78 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree / 2 + 2 : ℕ) := by
  by_cases large : 82 ≤ G.maxDegree
  · exact Cap83.reedAtMaximum G tri large
  · by_cases mid : 80 ≤ G.maxDegree
    · have hp : G.maxDegree / 2 + 2 = 42 := by omega
      rw [hp]
      exact (Cap81.cap81 G tri (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le
    · have hp : G.maxDegree / 2 + 2 = 41 := by omega
      rw [hp]
      exact (Cap79.cap79 G tri (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le

theorem reedFrom76_if_cap77 (tri : G.CliqueFree 3) (hd : 76 ≤ G.maxDegree)
    (cap77 : (∀ v, G.degree v ≤ 77) → G.Colorable 40) :
    G.chromaticNumber ≤ (G.maxDegree / 2 + 2 : ℕ) := by
  by_cases high : 78 ≤ G.maxDegree
  · exact reedFrom78 G tri high
  · have hp : G.maxDegree / 2 + 2 = 40 := by omega
    rw [hp]
    by_cases h : G.maxDegree ≤ 76
    · exact (Cap76Even.cap76 G tri (fun v => (G.degree_le_maxDegree v).trans h)).chromaticNumber_le
    · exact (cap77 (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le

end TriangleFreeTransition.Audit

#check TriangleFreeTransition.Cap76Even.cap76
#print axioms TriangleFreeTransition.Cap76Even.cap76
#check TriangleFreeTransition.Cap77PositiveResidual22.cap77OfResidual
#print axioms TriangleFreeTransition.Cap77PositiveResidual22.cap77OfResidual
#check TriangleFreeTransition.Cap79.cap79
#print axioms TriangleFreeTransition.Cap79.cap79
#check TriangleFreeTransition.Cap81.cap81
#print axioms TriangleFreeTransition.Cap81.cap81
#check TriangleFreeTransition.Cap83.reedAtCap
#print axioms TriangleFreeTransition.Cap83.reedAtCap
#check TriangleFreeTransition.Audit.reedFrom78
#print axioms TriangleFreeTransition.Audit.reedFrom78
#check TriangleFreeTransition.Audit.reedFrom76_if_cap77
#print axioms TriangleFreeTransition.Audit.reedFrom76_if_cap77
