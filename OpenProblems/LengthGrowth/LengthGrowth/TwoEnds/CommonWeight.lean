import LengthGrowth.TwoEnds.EvenLine

/-! # One arbitrarily small time weight for the odd and even center and both flat ends -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}

variable {J : D →L[ℂ] H}

theorem common_lines (hw : |w| ≤ 1/8) (hJ : IsCompactOperator J) (j : OrderTwo J)
    (hK : IsCompactOperator K) (k : LowerOrder K) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
      GoodLine (farL w+J) η ∧ EvenLine (farEven w+K) η := by
  obtain ⟨b,S,hb,i⟩ := even_spectrum hw hK k
  obtain ⟨η,a,c,d,m⟩ := avoid ((finite_exceptional hJ j hw).union hb) e
  refine ⟨η,a,c,d,line_estimate hJ j hw d (fun z hz => m z (Or.inl hz)),
    even_line_of_analytic hw k (S := S) d ?_⟩
  exact fun z hz => i z (by linarith) (fun h => m z (Or.inr h) hz)

theorem common_solvers (hw : |w| ≤ 1/8) (hJ : IsCompactOperator J) (j : OrderTwo J)
    (hK : IsCompactOperator K) (k : LowerOrder K) (rj : PreservesReal (farL w+J))
    (rk : ∀ d, realH ((farEven w+K) d) = (farEven w+K) (realE d))
    {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
      Solves (farL w+J) η ∧ Solves (farEven w+K) η ∧ Solves evenA η := by
  obtain ⟨η,a,b,c,p,q⟩ := common_lines hw hJ j hK k e
  exact ⟨η,a,b,c,center_solver p rj,q.solve rk,flat_solver (by linarith)⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.common_lines
#print axioms LengthGrowth.TwoEnds.common_solvers
