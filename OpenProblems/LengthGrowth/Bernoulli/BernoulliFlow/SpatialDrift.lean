import BernoulliFlow.SpatialFields

/-! # The tangential drift is a periodic primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

theorem swept_d (t u : ℝ) :
    HasDerivAt (materialLengthRate (X c t))
      (curvature (X c t) u*ActualFlow.force (X c t) u*speedX c t u) u := by
  have k := ((curvature_smooth (smooth c t) (reg c t)).continuous.fun_mul
    (force_smooth (smooth c t) (reg c t)).continuous).fun_mul
    (speed_smooth (smooth c t) (reg c t)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable 0 u)
    (k.stronglyMeasurableAtFilter _ _) k.continuousAt

theorem drift_d (t x : ℝ) :
    HasDerivAt (drift c t) (κ c t x*forceN c t x-dilation c t) x := by
  have i := (swept_d c t (point c t x)).comp x (point_d c t x)
  have p : HasDerivAt (sweep c t) _ x := i
  apply ((p.sub ((hasDerivAt_id' x).mul_const (stretch c t))).const_mul _).congr_deriv
  rw [show speed (X c t)=speedX c t by rfl]
  unfold κ forceN dilation
  field_simp [(speed_posX c t (point c t x)).ne']

theorem drift_zero (t : ℝ) : drift c t 0=0 := by
  unfold drift sweep point
  rw [mul_zero,(slice c t).inverse_zero]
  simp [materialLengthRate]

theorem drift_end (t : ℝ) : drift c t tau=0 := by
  have i := point_period c t 0
  rw [zero_add,show point c t 0=0 by unfold point;rw [mul_zero,(slice c t).inverse_zero],
    zero_add] at i
  rw [drift,sweep,i,stretch,mul_div_cancel₀ _ tp.ne',sub_self,mul_zero]

theorem drift_p (t : ℝ) : Function.Periodic (drift c t) tau := by
  let f (x : ℝ) := drift c t (x+tau)-drift c t x
  have h (x : ℝ) : HasDerivAt f 0 x := by
    apply ((translate_deriv (drift_d c t) tau x).sub (drift_d c t x)).congr_deriv
    rw [κ_p c t,forceN_p c t,sub_self]
  intro x
  have i := is_const_of_deriv_eq_zero (f:=f) (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) x 0
  unfold f at i
  rw [zero_add,drift_zero,drift_end,sub_zero] at i
  exact sub_eq_zero.mp i

theorem mean_work (t : ℝ) :
    av (fun x => κ c t x*forceN c t x)=dilation c t := by
  have i := av_int (drift_p c t) (drift_d c t) (by fun_prop)
  rw [av_sub (by fun_prop) continuous_const,av_c] at i
  exact sub_eq_zero.mp i
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.drift_d
#print axioms BernoulliFlow.Evolution.drift_p
#print axioms BernoulliFlow.Evolution.mean_work
