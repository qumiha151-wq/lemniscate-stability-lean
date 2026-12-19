import BernoulliFlow.Stretch

/-! # The speed of the moving label in normalized units -/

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

def dilation (t : ℝ) := rad c t^3*stretch c t
def drift (t x : ℝ) := rad c t^3*(sweep c t x-x*stretch c t)
def clockRate (t : ℝ) := (rad c t^4)⁻¹

@[fun_prop] theorem dilation_c : Continuous (dilation c) := by unfold dilation;fun_prop
@[fun_prop] theorem clock_c : Continuous (clockRate c) :=
  ((rad_c c).pow 4).inv₀ (fun x => pow_ne_zero _ (rp c x).ne')
theorem clock_pos (t : ℝ) : 0<clockRate c t := inv_pos.mpr (pow_pos (rp c t) _)

theorem drift_c : Continuous (Function.uncurry (drift c)) := by
  have h := sweep_c c
  unfold Function.uncurry at *
  unfold drift;fun_prop

theorem drift_fixed (t : ℝ) : Continuous (drift c t) :=
  by
    have i := (drift_c c).comp ((continuous_const (y:=t)).prodMk continuous_id')
    simp only [Function.uncurry,Function.comp_def] at i
    exact i

theorem label_d (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => label c s (point c t x))
      (clockRate c t*drift c t x) t := by
  apply ((lengthX_d c hf ht (point c t x)).div (rad_d c hf ht) (rp c t).ne').congr_deriv
  have e : materialLength (X c t) (point c t x)=rad c t*x :=
    (slice c t).arclength_inverse_left (rad c t*x)
  rw [e,clockRate,drift,sweep]
  field_simp [(rp c t).ne']

theorem point_rate (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => point c s x)
      (-(clockRate c t*drift c t x)*rad c t/(speedX c t (point c t x))) t := by
  have c0 : Continuous (fun z : ℝ×ℝ => speedX c z.1 z.2/rad c z.1) :=
    (speedX_c c).div ((rad_c c).comp continuous_fst) (fun z => (rp c z.1).ne')
  have p := inverse_time (f:=label c) (d:=fun s u => speedX c s u/rad c s)
    (u:=fun s => point c s x) (Eventually.of_forall (fun s u =>
      ((slice c s).arclength_hasDerivAt u).div_const _))
    c0.continuousAt (point_time c x).continuousAt (Eventually.of_forall (fun s => rx c s x))
    (div_pos (speed_posX c t _) (rp c t)).ne' (label_d c hf ht x)
  rw [div_div_eq_mul_div] at p
  exact p

theorem rad_factor (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (rad c) (clockRate c t*dilation c t*rad c t) t := by
  apply (rad_d c hf ht).congr_deriv
  unfold clockRate dilation;field_simp [(rp c t).ne']
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.point_rate
#print axioms BernoulliFlow.Evolution.rad_factor
