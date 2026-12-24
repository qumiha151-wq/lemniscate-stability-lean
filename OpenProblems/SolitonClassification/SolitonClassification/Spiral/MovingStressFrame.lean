import SolitonClassification.Spiral.UniversalOffset

/-! # Homogeneous stress correctors for a moving reference vector -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open FrozenStress (psi chi remJ)
variable {s t a b f g : ℝ} {r U V X Y : ℝ → ℝ}

/-- X and Y are the coordinates of the driven position in the stress frame.
The vector being resolved has its own velocity (f,g) in that frame. -/
structure Moving (s f g : ℝ) (r U V X Y : ℝ → ℝ) : Prop where
  pos : 0<r s
  osc : (U s^2/2)^2+V s^2=1
  dr : HasDerivAt r (-(V s*X s+U s^2/2*Y s)*V s/(2*r s)) s
  dU : HasDerivAt U (V s*(r s+U s*(V s*X s+U s^2/2*Y s)/(2*r s^2))) s
  dV : HasDerivAt V (-U s^3/2*(r s+U s*(V s*X s+U s^2/2*Y s)/(2*r s^2))) s
  dX : HasDerivAt X (f-(V s*X s+U s^2/2*Y s)*(U s^2/2)*Y s/r s^2) s
  dY : HasDerivAt Y (g+(V s*X s+U s^2/2*Y s)*(U s^2/2)*X s/r s^2) s

def dPsi (u v x y f g : ℝ) := u^3*(2*x*f-y*g)/6 - u*v*(f*y+x*g)/2
def dChi (u v x y f g : ℝ) := u*v*(2*x*f-2*y*g)/3 + u^3*(f*y+x*g)/3
def meanGain (x y : ℝ) := (2*x^2+y^2)/3
def gainError (u v x y p : ℝ) :=
  -((p^2-meanGain x y)*u*p/2)
  +p*(u^2/2)*(4*u*v*x*y/3+u^3*(y^2-x^2)/3)
  -chi u v x y*p*v/2

def corrected (a : ℝ) (r U V X Y : ℝ → ℝ) (s : ℝ) :=
  FrozenStress.correctedImpact r U V X Y s + a*U s

abbrev correctedH := FrozenStress.correctedOutgoing

theorem Moving.impact (d : Moving s f g r U V X Y) :
    HasDerivAt (FrozenStress.correctedImpact r U V X Y)
      (r s*g + remJ (U s) (V s) (X s) (Y s) (V s*X s+U s^2/2*Y s)/r s^4 -
       dPsi (U s) (V s) (X s) (Y s) f g/r s^2) s := by
  have ps := (((d.dU.pow 3).mul ((d.dX.pow 2).sub ((d.dY.pow 2).div_const 2))).div_const 6).sub
    ((((d.dU.mul d.dV).mul d.dX).mul d.dY).div_const 2)
  convert! (d.dr.mul d.dY).sub (ps.div (d.dr.pow 2) (pow_ne_zero _ d.pos.ne')) using 1
  unfold remJ dPsi
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [d.pos.ne']
  ring

end

/-! ## Removing the oscillatory normal velocity from the transverse drift -/

section
open FrozenStress (psi chi remJ)
variable {s t a b f g : ℝ} {r U V X Y : ℝ → ℝ}

def longitudinal (u v b : ℝ) := u^2/2 + b*v
def lateral (u v b : ℝ) := b*(u^2/2) - v

def noise (u v x y f g p : ℝ) := v*u*p/2 - dPsi u v x y f g

theorem Moving.offset
    (d : Moving s (a*longitudinal (U s) (V s) b)
      (a*lateral (U s) (V s) b) r U V X Y) :
    HasDerivAt (corrected a r U V X Y)
      (a*b*(r s*(U s^2/2)) +
       remJ (U s) (V s) (X s) (Y s) (V s*X s+U s^2/2*Y s)/r s^4 +
       a * noise (U s) (V s) (X s) (Y s)
         (longitudinal (U s) (V s) b) (lateral (U s) (V s) b)
         (V s*X s+U s^2/2*Y s)/r s^2) s := by
  apply (d.impact.add (d.dU.const_mul a)).congr_deriv
  unfold noise dPsi lateral
  field_simp [d.pos.ne']
  ring

theorem Moving.growth (d : Moving s f g r U V X Y) :
    HasDerivAt (correctedH r U V X Y)
      (meanGain (X s) (Y s) - r s^2*f +
       gainError (U s) (V s) (X s) (Y s) (V s*X s+U s^2/2*Y s)/r s^3 -
       dChi (U s) (V s) (X s) (Y s) f g/r s) s := by
  have ch := (((d.dU.mul d.dV).mul ((d.dX.pow 2).sub (d.dY.pow 2))).div_const 3).add
    ((((d.dU.pow 3).mul d.dX).mul d.dY).div_const 3)
  convert! (((d.dr.pow 2).mul d.dX).neg).sub (ch.div d.dr d.pos.ne') using 1
  have phase : meanGain (X s) (Y s) = (V s*X s+U s^2/2*Y s)^2-
      ((V s^2-U s^4/2)*(X s^2-Y s^2)/3+U s^2*V s*X s*Y s) := by
    unfold meanGain
    linear_combination -((2*X s^2+Y s^2)/3)*d.osc
  unfold gainError chi dChi
  rw [phase]
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  field_simp [d.pos.ne']
  ring

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Moving.impact
#print axioms ClosedSimilarity.Limits.Spiral.Moving.offset
#print axioms ClosedSimilarity.Limits.Spiral.Moving.growth
