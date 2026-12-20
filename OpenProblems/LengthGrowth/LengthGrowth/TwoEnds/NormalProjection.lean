import LengthGrowth.TwoEnds.AxisCondition

/-! # The geometric normal weight and integration by parts on either signed interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open Frame.Turning

variable {α x₀ y₀ : ℝ}

def normalCoord (k : ℝ → ℝ) (α s t : ℝ) :=
  -(point k α 0 0 t).1 * sin (angle k α s) + (point k α 0 0 t).2 * cos (angle k α s)

theorem normal_eq_weight (c : Continuous k) (α s t : ℝ) :
    normalCoord k α s t = weight s k t := by
  let θ := angle k α
  have a : Continuous (fun x => cos (θ x)) := continuous_cos.comp (angle_cont c α)
  have b : Continuous (fun x => sin (θ x)) := continuous_sin.comp (angle_cont c α)
  have r (x) : sin (phase s k x) = cos (θ x)*sin (θ s) - sin (θ x)*cos (θ s) := by
    rw [← angle_gap c α,sin_sub]
    unfold θ
    ring
  unfold normalCoord point weight
  simp only [r,zero_add]
  rw [intervalIntegral.integral_sub (f:=fun x => cos (θ x)*sin (θ s))
    (g:=fun x => sin (θ x)*cos (θ s))
    ((a.mul continuous_const).intervalIntegrable _ _)
    ((b.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold θ
  ring

theorem signed_variation (c : Continuous k) (h : Continuous f) (s α : ℝ) :
    (∫ x in (0:ℝ)..s, -sin (phase s k x)*phase s f x) =
      ∫ x in (0:ℝ)..s, normalCoord k α s x*f x := by
  have d := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=0) (b:=s) (u':=fun x => -sin (phase s k x)) (v':=fun x => -f x)
    (fun x _ => weight_deriv s c x) (fun x _ => phase_deriv s h x)
    ((continuous_sin.comp (phase_cont s c)).neg.intervalIntegrable _ _)
    (h.neg.intervalIntegrable _ _)
  have e : phase s f s = 0 := by simp [phase]
  have m : weight s k 0 = 0 := by simp [weight]
  simp only [e,m,mul_zero,zero_mul,sub_zero,zero_sub,mul_neg,intervalIntegral.integral_neg] at d
  simp_rw [normal_eq_weight c]
  exact (neg_injective d).symm

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.normal_eq_weight
#print axioms LengthGrowth.TwoEnds.signed_variation
