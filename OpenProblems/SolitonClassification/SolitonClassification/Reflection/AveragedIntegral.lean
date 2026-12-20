import SolitonClassification.Reflection.AveragedCoordinates

/-! # The fifth coordinate and the full averaged differential equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def accumulation (t H : ℝ) := cumulative (imagPart t) (bearing t H)/(omega0*t)

def orbit (t H : ℝ) : State :=
  ((abscissa t H,ordinate t H),(width t H,bearing t H),accumulation t H)

theorem imag_cont (t : ℝ) : Continuous (imagPart t) := by
  simp_rw [show imagPart t=(fun θ =>
    (drift.cosine (amplitude t) (major t)).eval (cos (2*θ))) from funext (imag_poly t)]
  unfold Quartic.eval
  fun_prop

variable {t : ℝ} (d : 0<t)
include d

theorem accumulation_d (H : ℝ) :
    HasDerivAt (accumulation t)
      (1/width t H/width t H*projection (abscissa t H) (ordinate t H) (bearing t H)) H := by
  apply (((cumulative_d (imag_cont t) _).comp H (bearing_d d H)).div_const (omega0*t)).congr_deriv
  change imagPart t (bearing t H)*(omega0*t/width t H^2)/(omega0*t)=
    1/width t H/width t H*imagPart t (bearing t H)
  have := omega0_pos
  field_simp

theorem orbit_d (H : ℝ) :
    HasDerivAt (orbit t) (velocity (1/width t H) (abscissa t H) (ordinate t H)
      (width t H) (bearing t H)) H := by
  have w := bearing_d d H
  rw [heading_velocity d] at w
  exact ((abscissa_d d H).prodMk (ordinate_d d H)).prodMk
    (((width_d d H).prodMk w).prodMk (accumulation_d d H))

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.accumulation_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.orbit_d
