import LengthGrowth.TwoEnds.MeanTangent

/-! # Immersed plane loops with a real angle lift and actual signed curvature -/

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

open LengthGrowth.Inflections

variable {X Y θ K : ℝ → ℝ} {r : ℝ}

structure PlaneLoop (n : ℤ) (r : ℝ) (X Y θ K : ℝ → ℝ) : Prop where
  positive : 0 < r
  closed : Function.Periodic X 4 ∧ Function.Periodic Y 4
  smooth : ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ K
  turn : ∀ x, θ (x+4) = θ x + n*(2*π)
  tangent : ∀ x, HasDerivAt X (r*cos (θ x)) x ∧ HasDerivAt Y (r*sin (θ x)) x
  curvature : ∀ x, HasDerivAt θ (r*K x) x

def normSpeed (X Y : ℝ → ℝ) (x : ℝ) := √((deriv X x)^2+(deriv Y x)^2)

def signedK (X Y : ℝ → ℝ) (x : ℝ) :=
  (deriv X x * deriv (deriv Y) x - deriv Y x * deriv (deriv X) x)/(normSpeed X Y x)^3

namespace PlaneLoop
variable (h : PlaneLoop n r X Y θ K)
include h

theorem speed (x : ℝ) : normSpeed X Y x = r := by
  rw [normSpeed,(h.tangent x).1.deriv,(h.tangent x).2.deriv,mul_pow,mul_pow,← mul_add,
    cos_sq_add_sin_sq,mul_one,Real.sqrt_sq h.positive.le]

theorem length : planeLength X Y = 4*r := by
  change (∫ x in (0:ℝ)..4, normSpeed X Y x) = _
  simp only [h.speed,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem signed : signedK X Y = K := by
  funext x
  have a : deriv X = fun y => r*cos (θ y) := funext fun y => (h.tangent y).1.deriv
  have b : deriv Y = fun y => r*sin (θ y) := funext fun y => (h.tangent y).2.deriv
  have p := h.positive
  have d : deriv (deriv X) x = r*(-sin (θ x)*(r*K x)) := by
    rw [a]
    exact ((h.curvature x).cos.const_mul r).deriv
  have e : deriv (deriv Y) x = r*(cos (θ x)*(r*K x)) := by
    rw [b]
    exact ((h.curvature x).sin.const_mul r).deriv
  rw [signedK,h.speed,d,e,(h.tangent x).1.deriv,(h.tangent x).2.deriv]
  field_simp
  linear_combination K x * (cos_sq_add_sin_sq (θ x))

end PlaneLoop

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.PlaneLoop.speed
#print axioms LengthGrowth.TwoEnds.PlaneLoop.length
#print axioms LengthGrowth.TwoEnds.PlaneLoop.signed
