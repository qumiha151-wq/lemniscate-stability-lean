import BernoulliFlow.Spin

/-! # An arclength origin transported by the mean drift -/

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

def offset (t : ℝ) := ∫ u in (0:ℝ)..t,clockRate c u*av (drift c u)
def labelAt (t x : ℝ) := point c t (x+offset c t)

theorem drift_avg_c : Continuous (fun t => av (drift c t)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀:=0)
    (μ:=volume) (drift_c c) (continuous_const (y:=tau))).div_const tau

theorem offset_time (t : ℝ) :
    HasDerivAt (offset c) (clockRate c t*av (drift c t)) t := by
  have i := (clock_c c).fun_mul (drift_avg_c c)
  exact intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable ..)
    (i.stronglyMeasurableAtFilter _ _) i.continuousAt

@[fun_prop] theorem offset_c : Continuous (offset c) := cont (offset_time c)

theorem labelAt_c (x : ℝ) : Continuous (fun t => labelAt c t x) := by
  have i := (point_c c).comp (continuous_id'.prodMk ((offset_c c).const_add x))
  simp only [Function.comp_def,Function.uncurry] at i
  exact i

theorem moving (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => labelAt c s x)
      (clockRate c t*V c t (x+offset c t)*rad c t/speedX c t (labelAt c t x)) t := by
  have c0 : Continuous (fun z : ℝ×ℝ => speedX c z.1 z.2/rad c z.1) :=
    (speedX_c c).div ((rad_c c).comp continuous_fst) (fun z => (rp c z.1).ne')
  have e (s : ℝ) : label c s (labelAt c s x)-offset c s=x := by rw [labelAt,rx,add_sub_cancel_right]
  have i := inverse_time (f:=fun s y => label c s y-offset c s)
    (d:=fun s u => speedX c s u/rad c s) (u:=fun s => labelAt c s x)
    (Eventually.of_forall (fun s u =>
      (((slice c s).arclength_hasDerivAt u).div_const (rad c s)).sub_const _))
    c0.continuousAt (labelAt_c c x).continuousAt (Eventually.of_forall e)
    (div_pos (speed_posX c t _) (rp c t)).ne'
    ((label_d c hf ht (x+offset c t)).sub (offset_time c t))
  apply i.congr_deriv
  rw [div_div_eq_mul_div,V];ring
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.moving
