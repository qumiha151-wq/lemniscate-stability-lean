import LengthGrowth.ActualFlow.RealPlaneSharp

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

/-- The frequency component of the shooting error is zero. -/
def lin (y : State) (e : V4) : V4 :=
  ![e 1, e 2 - 3/2*(y 0)^2*e 0, y 3*e 0 + y 0*e 3, -y 2*e 0 - y 0*e 2]

structure Control where
  rho : V4 → ℝ
  C : ℝ
  lower : ∀ x, ‖x‖ ≤ rho x
  upper : ∀ x, rho x ≤ C * ‖x‖
  cont : Continuous rho
  nonneg : 0 ≤ C

/-- The comparison applies on any closed subinterval. Only the
interior derivative and a constant forcing bound are needed. -/
def LinearBound (c : Control) (Y : ℝ → State) (a b μ : ℝ) : Prop :=
  ∀ (e : ℝ → V4) (r : ℝ), a ≤ b → 0 ≤ r → ContinuousOn e (Icc a b) →
    (∀ t ∈ Ioo a b, ∃ v : V4, HasDerivAt e v t ∧ ‖v - lin (Y t) (e t)‖ ≤ r) →
    c.rho (e b) ≤ exp (μ*(b-a)) * (c.rho (e a) + c.C*(b-a)*r)

theorem Control.positive (c : Control) (x : V4) : 0 ≤ c.rho x :=
  (norm_nonneg _).trans (c.lower x)

theorem Control.zero (c : Control) : c.rho 0 = 0 := by
  exact le_antisymm (by simpa using c.upper 0) (c.positive _)

end LengthGrowth.RotatingFront.Short
