import LengthGrowth.ActualFlow.StressDirectionalPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace LengthGrowth.StressPhase

theorem projected_angle_integral (a d:ℝ):
    (d-|Real.sin d|)/2≤∫x in a..a+d,(Real.cos x)^2 := by
  have e:=Real.sin_sub_sin (2*(a+d)) (2*a)
  rw [show (2*(a+d)-2*a)/2=d by ring,show (2*(a+d)+2*a)/2=2*a+d by ring,
    Real.sin_two_mul,Real.sin_two_mul] at e
  have bound:|Real.sin d * Real.cos (2*a+d)|≤|Real.sin d|:=by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  rw [integral_cos_sq]
  nlinarith only [e,(abs_le.mp bound).1]

theorem projected_angle_cost_pos {d:ℝ} (hd:0<d):0<(d-|Real.sin d|)/2:=by
  have h:=Real.abs_sin_lt_abs hd.ne'
  rw [abs_of_pos hd] at h
  linarith

theorem projected_turning_window {a b d η:ℝ} {θ k:ℝ→ℝ}
    (hab:a≤b) (_hd:0≤d) (heta:0≤η) (arc:θ a+d≤θ b)
    (der:∀x,HasDerivAt θ (k x) x) (ck:Continuous k) (floor:∀x∈Icc a b,η≤k x):
    η*((d-|Real.sin d|)/2)≤∫x in a..b,k x^2*(Real.cos (θ x))^2 := by
  have theta:Continuous θ:=continuous_iff_continuousAt.mpr (fun x=>(der x).continuousAt)
  have cs:Continuous (fun x:ℝ=>(Real.cos x)^2):=Real.continuous_cos.pow 2
  have more:(∫x in θ a..θ a+d,(Real.cos x)^2)≤∫x in θ a..θ b,(Real.cos x)^2:=by
    have joined:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (cs.intervalIntegrable (θ a) (θ a+d)) (cs.intervalIntegrable (θ a+d) (θ b))
    linarith only [joined,intervalIntegral.integral_nonneg (μ:=volume) arc (fun x _=>sq_nonneg (Real.cos x))]
  have sub:=intervalIntegral.integral_comp_mul_deriv (a:=a) (b:=b) (fun x _=>der x) ck.continuousOn cs
  have s:=mul_le_mul_of_nonneg_left ((projected_angle_integral (θ a) d).trans more) heta
  rw [←sub,←intervalIntegral.integral_const_mul] at s
  apply s.trans
  apply intervalIntegral.integral_mono_on hab ((continuous_const.mul ((cs.comp theta).mul ck)).intervalIntegrable a b)
    (((ck.pow 2).mul (cs.comp theta)).intervalIntegrable a b)
  intro x hx
  change η * ((Real.cos (θ x))^2 * k x) ≤ (k x)^2 * (Real.cos (θ x))^2
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (floor x hx)) (heta.trans (floor x hx))) (sq_nonneg (Real.cos (θ x)))]

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.projected_turning_window
