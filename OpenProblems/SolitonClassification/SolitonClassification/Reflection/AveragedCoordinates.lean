import SolitonClassification.Reflection.EllipseComponents

/-! # The averaged body coordinates solve their first-order equations -/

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

def width (t H : ℝ) := weight t (anomaly t H)
def abscissa (t H : ℝ) := x t (bearing t H)
def ordinate (t H : ℝ) := y t (bearing t H)

variable {t : ℝ} (d : 0<t)
include d

theorem width_pos (H : ℝ) : 0<width t H := weight_pos _ d

theorem width_d (H : ℝ) :
    HasDerivAt (width t) (1/width t H*(-width t H*(2*abscissa t H/3))) H := by
  apply ((weight_d t _).comp H (anomaly_d d H)).congr_deriv
  have v := body_x d (anomaly t H)
  have p := width_pos d H
  unfold width abscissa bearing at *
  rw [D] at v
  field_simp
  linear_combination v

theorem abscissa_d (H : ℝ) :
    HasDerivAt (abscissa t)
      (1/width t H*(γ+(abscissa t H^2-ordinate t H^2)/3)) H := by
  apply (((bearing_d d H).const_mul 2).sin.const_mul (amplitude t)).congr_deriv
  rw [heading_velocity d]
  have v := body_circle d (bearing t H)
  have p := width_pos d H
  unfold width abscissa ordinate at *
  rw [y] at v ⊢
  field_simp
  linear_combination -v

theorem ordinate_d (H : ℝ) :
    HasDerivAt (ordinate t) (1/width t H*(2*abscissa t H*ordinate t H/3)) H := by
  apply ((((bearing_d d H).const_mul 2).cos.const_mul (amplitude t)).sub_const
    (major t)).congr_deriv
  rw [heading_velocity d,abscissa,ordinate,x,width];ring

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.width_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.abscissa_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.ordinate_d
