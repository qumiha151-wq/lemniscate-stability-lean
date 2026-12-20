import SolitonClassification.Transverse.ThresholdMatching
import SolitonClassification.SupportFlowContinuity

/-! # The exact equation on the scale of the turn has one small constant driving term -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def markTime (x : ℝ) := p.z.time (p.innerTime x)
def innerState (x : ℝ) : Phase :=
  ![p.z.x.k (p.markTime x)/p.z.R,p.z.x.v (p.markTime x)/p.z.R^2,
    -p.z.x.F (p.markTime x)/p.z.R^3,p.z.x.G (p.markTime x)/p.z.R^3]

theorem markTime_eq (x : ℝ) : p.markTime x = p.z.R^3 + x/p.z.R := by
  have := p.z.pos
  unfold markTime Run.time innerTime
  field_simp

theorem markTime_d (x : ℝ) : HasDerivAt p.markTime (1/p.z.R) x := by
  rw [funext p.markTime_eq]
  exact ((hasDerivAt_id' x).div_const p.z.R).const_add _

theorem inner_d (x : ℝ) : HasDerivAt p.innerState (rhs p.layer (p.innerState x)) x := by
  have := p.z.pos
  have d := p.markTime_d x
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [innerState,rhs,layer]
  · apply (((p.z.x.dk _).comp x d).div_const p.z.R).congr_deriv
    field_simp
  · apply (((p.z.x.dv _).comp x d).div_const (p.z.R^2)).congr_deriv
    field_simp
    ring
  · apply (((p.z.x.dF _).neg.comp x d).div_const (p.z.R^3)).congr_deriv
    field_simp
  · apply (((p.z.x.dG _).comp x d).div_const (p.z.R^3)).congr_deriv
    field_simp
    ring

theorem inner_eq : p.innerState = solution p.layer (p.innerState 0) :=
  (exists_unique_solution _ _).unique ⟨rfl,p.inner_d⟩
    ⟨solution_zero _ _,solution_derivative _ _⟩

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.inner_eq
