import SolitonClassification.Limits.LimitShapes

/-! # Length, periodicity and unit speed in scaled arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def length := p.c.period/p.A
theorem length_pos : 0<p.length := div_pos p.c.period_pos p.Ap

theorem arcAt_period (t : ℝ) :
    p.arcAt (t+p.length)=p.arcAt t+p.c.period := by
  rw [arcAt,arcAt,length,mul_add,mul_div_cancel₀ _ p.Ap.ne',add_assoc]

theorem closed : Function.Periodic p.slow.Y p.length := by
  intro t
  change p.X (p.arcAt (t+p.length))/p.A=p.X (p.arcAt t)/p.A
  have h : Function.Periodic p.X p.c.period := p.c.lowBendingCurve.curve_periodic
  rw [p.arcAt_period,h]

theorem stress_closed : Function.Periodic p.slow.W p.length := by
  intro t
  have h : Function.Periodic p.T p.c.period := p.c.lowBendingCurve.tangent_periodic
  simp only [Motion.W,slow,arcAt_period,p.c.periodic_k _,p.c.periodic_v _,
    h _]

theorem lipschitz (s t : ℝ) : dist (p.slow.Y s) (p.slow.Y t)≤dist s t := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,←one_mul ‖s-t‖]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (p.slow.dY x).hasDerivWithinAt) (fun x _ => (p.slow.unit x).le)
    (mem_univ _) (mem_univ _)

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.closed
#print axioms ClosedSimilarity.Limits.Profile.stress_closed
#print axioms ClosedSimilarity.Limits.Profile.lipschitz
