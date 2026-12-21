import LengthGrowth.TwoEnds.ChartDerivative

/-! # An exact multiplier factorization for the nonlinear curvature equation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Differential

variable {r b c f g z : ℝ}

def c4 (z : ℝ) := 1-z^4
def c3 (z b : ℝ) := 6*b*z^5

def c2 (k u z b c : ℝ) :=
  4*c*z^5 - 15*b^2*z^6 + 5/2*((1-z^2)*(k+u)^2 - (2*k+u)*u)

def c1 (k p g u v z b c f h r : ℝ) :=
  f*z^5 - 10*b*c*z^6 + 15*b^3*z^7 + 5/2*(k+u)^2*b*z^3
    - 3*(k+u)*z^2*v - 6*p*(u*z-k*(1-z)) - g*(1-z) + (h+r)*z

def c0 (k q u : ℝ) :=
  -(5/2)*u*q - (1/2)*u*(10*k^3 + 10*k^2*u + 5*k*u^2 + u^3)

def generator (k p q j g : ℝ) :=
  -j - 5/2*k^2*q - 3*k*p^2 - 1/2*k^5 + 1/2*k + g*p

def linear (k p q g u v v₂ v₄ h : ℝ) :=
  -v₄ - 5/2*k^2*v₂ + (g-6*k*p)*v +
    (1/2-5*k*q-3*p^2-5/2*k^4)*u + h*p

theorem factorization (k p q j g u v v₂ v₃ v₄ z b c f h e r : ℝ) :
    generator (k+u) (p+z*v) (q+second z b v v₂)
      (j+fourth z b c f v v₂ v₃ v₄) (g+h+e) + r*(p+z*v) =
      generator k p q j g + linear k p q g u v v₂ v₄ h +
      (c0 k q u * u + c1 k p g u v z b c f (h+e) r * v +
       c2 k u z b c * v₂ + c3 z b * v₃ + c4 z * v₄ + p*(e+r)) := by
  unfold generator linear second fourth c0 c1 c2 c3 c4
  ring

end Differential
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Differential.factorization
