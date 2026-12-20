import SolitonClassification.Gap.CoreLimit

/-! # Exact factorization at the angular defect scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def scale := s.ε^2/s.ν^4
def κ (t : ℝ) := s.ν^4/s.A.w t/s.vU t
def force (t : ℝ) := s.p.D*s.phase t*((s.κ t:ℂ)*(s.mean t+s.tail t))
def dU (t : ℝ) := s.σ t*s.vU t

theorem scale_pos : 0<s.scale := div_pos (sq_pos_of_pos s.ep) (pow_pos s.νp _)
theorem scale_eq : s.scale=separation s.p^2*s.ν^2 := by
  have h := s.νp
  rw [scale,show separation s.p=s.ε/s.ν^3 from rfl]
  field_simp

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem split_weight (t : ℝ) : s.weight t=s.vU t*s.scale*s.κ t := by
  have h := s.νp
  have j := s.wp t
  have l := d.vU_ne t
  rw [Support.weight,Support.scale,Support.κ]
  field_simp

theorem rate_E (t : ℝ) :
    HasDerivAt s.E ((s.dU t:ℂ)*s.scale*s.force t) t := by
  apply (s.E_d t).congr_deriv
  rw [d.split_weight,Support.dU,Support.force]
  push_cast
  ring

end Directed

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem scale : Tendsto (fun n => (s n).scale) atTop (𝓝 0) := by
  have h := (a.step.scale.pow 2).mul (a.thin.pow 2)
  norm_num at h
  exact h.congr fun n => (s n).scale_eq.symm

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.rate_E
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.scale
