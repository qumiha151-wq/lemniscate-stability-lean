import SolitonClassification.Gap.LocalError

/-! # Quantitative remainder estimates for the four corrected rates. -/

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

theorem vx_error (t : ℝ) : |s.vx t-meanX s.p.a (s.A.x t) (s.A.y t)|≤s.err t*s.height t^2 := by
  rw [vx,add_sub_cancel_left]
  exact s.scaled_error 2 (bound.ex s t) rfl

theorem vy_error (t : ℝ) : |s.vy t-meanY s.p.b (s.A.x t) (s.A.y t)|≤s.err t*s.height t^2 := by
  rw [vy,add_sub_cancel_left]
  exact s.scaled_error 2 (bound.ey s t) rfl

theorem vw_error (t : ℝ) : |s.vw t+s.A.w t*(2*s.A.x t/3)|≤s.A.w t*s.err t*s.height t := by
  rw [vw,neg_mul,add_comm (-_),neg_add_cancel_right,s.error_product,mul_assoc _ (s.height t),←sq]
  exact s.bound_eps _ (bound.ew s t) rfl

theorem vψ_error (t : ℝ) : |s.vψ t+s.A.y t/3|≤s.err t*s.height t := by
  rw [vψ,neg_div,add_comm (-_),neg_add_cancel_right,←pow_one (s.height t)]
  exact s.scaled_error 1 (bound.et s t) rfl

end Support

theorem cap_limit {s : ℕ → Support} (i : Intermediate (fun n => (s n).p)) :
    Tendsto (fun n => (s n).cap) atTop (𝓝 0) := by
  simpa only [Support.cap,zero_mul,mul_zero] using! (i.scale.mul_const ceiling).const_mul budget

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.vx_error
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.vw_error
#print axioms ClosedSimilarity.Limits.Selected.Gap.cap_limit
