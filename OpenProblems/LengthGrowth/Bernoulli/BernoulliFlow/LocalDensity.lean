import BernoulliFlow.MultiplierWeights
import BernoulliFlow.QuadraticTable

/-! # The local differential expression and its boundary term -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Bound

def phi (u w y h z e : ℝ) :=
  (-2*(fA u w)*h*y) +
  (-2*(fB u w)*z*y) +
  ((fC u w)*h^2) +
  ((fD u w)*h*z) +
  ((fE u w)*z^2) +
  (-2*(fF u w)*e*y) +
  ((fG u w)*h*e) +
  ((fH u w)*z*e) +
  ((fI u w)*e^2) +
  ((fJ u w)*y^2) +
  ((fK u w)*h^3) +
  ((fL u w)*h^2*z) +
  ((fM u w)*h^2*y) +
  ((fN u w)*h^2*e)

def divergence (u w m y h z g e : ℝ) :=
  (-2*(fA u w)*h*g-2*(fA u w)*y^2-2*(dA u w)*h*y) +
  (-2*(fB u w)*z*g-2*(fB u w)*(vel w)*h*y-2*(dB u w)*z*y) +
  ((dC u w)*h^2+2*(fC u w)*h*y) +
  ((dD u w)*h*z+(fD u w)*y*z+(fD u w)*(vel w)*h^2) +
  ((dE u w)*z^2+2*(fE u w)*(vel w)*h*z) +
  (-2*(fF u w)*e*g-2*(fF u w)*h*y-2*(dF u w)*e*y) +
  ((dG u w)*h*e+(fG u w)*y*e+(fG u w)*h^2) +
  ((dH u w)*z*e+(fH u w)*(vel w)*h*e+(fH u w)*h*z) +
  ((dI u w)*e^2+2*(fI u w)*h*e) +
  ((dJ u w)*y^2+2*(fJ u w)*g*y) +
  (m*((dK u w)*h^2+3*(fK u w)*h*y)) +
  (m*((dL u w)*h*z+2*(fL u w)*y*z+(fL u w)*(vel w)*h^2)) +
  (m*((dM u w)*h*y+2*(fM u w)*y^2+(fM u w)*h*g)) +
  (m*((dN u w)*h*e+2*(fN u w)*y*e+(fN u w)*h^2))

def shift (u m h z : ℝ) :=
  (5/4*(cur u)^2+3/2*cur u*m+m^2/2)*h-(cur u+m)*z/2

def rest (u m h z : ℝ) :=
  (17/48*(cur u)^4+5/36*(cur u)^3*m-15/4*r^4)*h^2-
  (5/18*(cur u)^3+(cur u)^2*(cur u+m)/4)*h*z-(cur u+m)^2/4*z^2

def primitiveTest (u w h z e : ℝ) :=
  (vel w*h/4+(cur u)^3*e/6)^2-(z-3/4*vel w*e)^2+0.65^2*h^2

def expression (u w m y h z q e : ℝ) :=
  q^2+rest u m h z-0.03*h^2-
    0.94556*(h^2-3.8*e^2)-2.68545*primitiveTest u w h z e-
    divergence u w m y h z (q-shift u m h z) e

def point (u w v y h z q e : ℝ) : Gram.Point where
  u := u
  w := w
  v := v
  coord := fun i => match i with
    | 0 => y
    | 1 => h
    | 2 => z
    | 3 => q
    | _ => e

end Bound

end Contraction

end BernoulliFlow
