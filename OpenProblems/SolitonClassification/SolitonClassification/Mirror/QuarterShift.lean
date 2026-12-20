import SolitonClassification.Reflection.ExhaustivePairs

/-! # All time lifts of the elliptic axes and the exact accumulated correction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def elapsedAt (n : ℕ) (a : ℝ) := n*quarterMass a

variable {a : ℝ} (i : 0<a)

theorem step_time (n : ℕ) (a : ℝ) : elapsedAt (n+2) a=elapsedAt n a+2*quarterMass a := by
  unfold elapsedAt;push_cast;ring

theorem beta_period (a ξ : ℝ) : Bearing.beta a (ξ+π)=Bearing.beta a ξ+π := by
  rw [Bearing.beta,Bearing.beta,Bearing.side,Bearing.side,Bearing.forward,Bearing.forward,
    sin_add_pi,cos_add_pi,neg_sq,neg_sq,mul_neg,mul_neg,neg_mul,neg_neg]
  ring

include i

theorem bearing_step (H : ℝ) : Reflection.bearing a (H+2*quarterMass a)=Reflection.bearing a H+π := by
  rw [Reflection.bearing,Oval.anomaly_step i,beta_period,Reflection.bearing]

theorem accumulation_step (H : ℝ) :
    accumulation a (H+2*quarterMass a)=accumulation a H+2*defect a := by
  have c := imag_cont a
  rw [accumulation,accumulation,bearing_step i,cumulative,cumulative,
    ←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (Reflection.bearing a H))
      (c.intervalIntegrable (Reflection.bearing a H) (Reflection.bearing a H+π)),imag_half i,defect_eq i]
  ring

theorem orbit_step (H : ℝ) :
    orbit a (H+2*quarterMass a)=
      ((abscissa a H,ordinate a H),(width a H,Reflection.bearing a H+π),accumulation a H+2*defect a) := by
  simp only [orbit,abscissa,ordinate,width,bearing_step i,Oval.anomaly_step i,accumulation_step i,
    x,y,mul_add,sin_add_two_pi,cos_add_two_pi,weight,weight_sq,sin_add_pi,cos_add_pi,neg_sq]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.orbit_step
