import SolitonClassification.Gap.AngularTail

/-! # Convert the measured cubic drift to the bounded flux variables -/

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


def localForce (t : ℝ) := s.p.D*((s.κ t:ℂ)*(s.mean t+s.tail t))

theorem force_eq (t : ℝ) : s.force t=s.phase t*s.localForce t := by rw [force,localForce];ring

theorem project (t : ℝ) : conj (s.E t)*s.force t=conj (s.core t)*s.localForce t := by
  rw [s.E_eq,s.force_eq,map_mul,mul_mul_mul_comm,s.phase_sq,one_mul]

theorem flux_linear (b : Cubic) (t : ℝ) (z : ℂ) :
    s.flux b t z=conj z*s.flux b t 1 := by
  simp only [flux,normalizedFlux,map_one,one_mul]
  ring

theorem normalized (t : ℝ) (h : s.j t≠0) :
    (s.κ t:ℂ)*s.mean t=((s.A.y t/s.vU t:ℝ):ℂ)*s.flux drift t 1 := by
  have a := change_flux drift (s.rp t) (x := s.A.x t) (y := s.A.y t)
    (s.scaled_y t) h 1 1 (by simp)
  rw [s.rq,s.eq,one_mul,map_one,one_mul,one_mul] at a
  change _ = ((s.A.y t/s.vU t:ℝ):ℂ)*normalizedFlux _ _ _ _ _ _ _
  rw [κ,mean,Complex.ofReal_div,Complex.ofReal_div (s.A.y t),div_mul_eq_mul_div,a,
    div_mul_eq_mul_div]
  rfl

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.normalized
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.project
