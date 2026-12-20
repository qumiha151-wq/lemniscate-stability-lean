import SolitonClassification.Reflection.SampleField

/-! # A global mass clock for the explicit averaged orbit -/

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

def weight (t x : ℝ) := ovalWeight t x^2

def elapsed (t x : ℝ) :=
  ((1+t^2)*x+(1-t^2)*sin x*cos x)/(2*omega0)

def anomaly (t : ℝ) := Function.invFun (elapsed t)
def bearing (t H : ℝ) := Bearing.beta t (anomaly t H)

theorem weight_d (t x : ℝ) :
    HasDerivAt (weight t) (-2*(1-t^2)*sin x*cos x) x := by
  rw [show weight t=fun u => cos u^2+t^2*sin u^2 from funext (weight_sq t)]
  apply (((hasDerivAt_cos x).pow 2).add (((hasDerivAt_sin x).pow 2).const_mul (t^2))).congr_deriv
  ring

theorem elapsed_d (t x : ℝ) :
    HasDerivAt (elapsed t) (weight t x/omega0) x := by
  have q := (((hasDerivAt_id' x).const_mul (1+t^2)).add
    (((hasDerivAt_sin x).const_mul (1-t^2)).mul (hasDerivAt_cos x))).div_const (2*omega0)
  apply q.congr_deriv
  rw [weight,weight_sq]
  have := omega0_pos
  field_simp
  linear_combination -(1+t^2)*(sin_sq_add_cos_sq x)

theorem elapsed_iso {t : ℝ} (d : 0<t) :
    ∃ g : ℝ ≃o ℝ, ∀ x, g x=elapsed t x := by
  apply real_clock (elapsed_d t) (div_pos (lt_min (show (0:ℝ)<1 by norm_num)
    (sq_pos_of_pos d)) omega0_pos)
  intro x
  apply div_le_div_of_nonneg_right _ omega0_pos.le
  rw [weight,weight_sq]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (t^2)) (sq_nonneg (cos x)),
    mul_le_mul_of_nonneg_right (min_le_right 1 (t^2)) (sq_nonneg (sin x)),
    congrArg (min 1 (t^2)*·) (sin_sq_add_cos_sq x)]

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.elapsed_iso
