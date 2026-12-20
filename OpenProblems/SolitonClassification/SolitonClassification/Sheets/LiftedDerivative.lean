import SolitonClassification.Sheets.AngleTranslation

/-! # Differentiate the angle-shift and projection identities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem endpoint_d {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : P × E} {F : P × E → Family.Data E}
    (s : ContDiffAt ℝ ∞ F b) (x : E) :
    HasDerivAt (fun t : ℝ => F (b.1,b.2+t • x) ⊤) (linearPart F b ⊤ x) 0 := by
  have a : HasDerivAt (fun t : ℝ => (b.1,b.2+t • x)) ((0:P),x) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) b.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const x).const_add b.2)
  have d : HasFDerivAt F (fderiv ℝ F b) (b.1,b.2+(0:ℝ) • x) := by
    rw [zero_smul,add_zero]
    exact (s.differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousMap.evalCLM ℝ (⊤:Index) : Family.Data E →L[ℝ] E).hasFDerivAt.comp_hasDerivAt
    0 (d.comp_hasDerivAt 0 a)

variable {θ : ℝ} {a : Launch} {G : ReturnMap} (s : Ready θ a G)
include s

theorem Ready.column (r : ℝ) :
    linearPart G a ⊤ (0,r)=(0,r) := by
  have y : HasDerivAt (fun t : ℝ => addAngle (G a ⊤) (t*r)) ((0:Body),r) 0 := by
    simpa only [one_mul] using! (hasDerivAt_const (0:ℝ) (G a ⊤).1).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add (G a ⊤).2)
  apply (endpoint_d s.smooth _).unique
  apply y.congr_of_eventuallyEq
  have h : Tendsto (fun t : ℝ => t*r) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_id' (X:=ℝ)).mul (continuous_const (y:=r))).tendsto 0
  filter_upwards [h.eventually s.spun] with t j
  rw [show a.2+t • ((0:Body),r)=addAngle a.2 (t*r) by
    ext <;> simp [addAngle]]
  exact j

theorem Ready.reduced {F : MapFamily} (v : ReturnsAt F (forget a)) (w : Frame) :
    (linearPart G a ⊤ w).1=linearPart F (forget a) ⊤ w.1 := by
  have j : HasDerivAt (fun t : ℝ => (G (a.1,a.2+t • w) ⊤).1) (linearPart G a ⊤ w).1 0 :=
    (endpoint_d s.smooth w).fst
  apply j.unique
  apply (endpoint_d v.1 w.1).congr_of_eventuallyEq
  have m : Continuous (fun t : ℝ => (a.1,a.2+t • w)) := by fun_prop
  have c : Tendsto (fun t : ℝ => (a.1,a.2+t • w)) (𝓝 0) (𝓝 a) := by
    simpa using m.tendsto 0
  exact c.eventually (s.projects v)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.column
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.reduced
