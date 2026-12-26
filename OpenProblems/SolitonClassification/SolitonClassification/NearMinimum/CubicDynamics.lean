import SolitonClassification.NearMinimum.OscillatorPulse
import SolitonClassification.Spiral.RegularDrift

/-! # Exact wave equations and angular correction in cube-root phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

/-- A point of a driven wave, in common time. Here h and v are oscillator
coordinates, i = 1/t and z = kt. P is the power of the cut radius, B is
the pitch in units of k, and a is the real part of the unit generator.
The sign of W is chosen for positive coupling. -/
structure State where
  h : ℝ
  v : ℝ
  i : ℝ
  z : ℝ
  P : ℝ
  B : ℝ
  a : ℝ
  A : ℝ
  W : ℝ
  Y : ℝ
  J : ℝ

namespace State
variable (s : State)

def k := s.z*s.i
def b := s.k*s.B
def u := s.h^2/2
def m := s.A^3
def p := -s.v*s.W+s.u*s.Y
def skew := s.h*s.p/(2*s.m)
def G := (1+s.i^3*s.skew)⁻¹
def input : Frame.Pack :=
  ![s.h,s.v,-s.W,s.Y,s.b/s.a,s.a*s.P*s.z^2*s.A^2]
def cost (j : Fin 4) := Frame.poly s.input j
def jump := s.cost 0/s.A^2
def offset := (s.J-s.i^2*s.jump)/s.A
def turn := s.h^3/6*s.W/s.m

/-- The first, second and fourth rates below are multiplied by t. -/
def dM := -(9/2)*s.p*s.v*s.G-3*s.m
def dW := -3*s.z^2*s.P*(s.a*s.u+s.b*s.v)*s.G/s.A + 3*s.p*s.u*s.Y*s.G/s.m
def dJ := 3*s.k*s.z^2*s.P*s.B*s.u*s.G + 3*s.i^3*s.cost 2*s.G/s.A^5
def dL := -3*s.p*s.u*s.G/s.m

structure Valid : Prop where
  pos : 0<s.A
  real : 0<s.a
  unit : s.a^2+s.b^2=1
  phase : 0<1+s.i^3*s.skew
  impact : s.Y=s.i*s.offset

/-- Regular coefficients of the small corrections. -/
def gain := -s.skew*s.G
def realErr := -(s.z*s.B)^2/(1+s.a)
def driftErr := s.i*s.realErr*s.u+s.z*s.B*s.v
def mix := -s.v*s.W*s.i^2*s.gain+s.u*s.offset*s.G

def errM := -(9/2)*s.mix*s.v
def errW := -3*s.z^2*s.P*(s.driftErr*s.G+s.u*s.i^2*s.gain)/s.A +
  3*s.p*s.u*s.offset*s.G/s.m
def errJ := 3*s.k*s.z^2*s.P*s.B*s.u*s.i*s.gain + 3*s.i*s.cost 2*s.G/s.A^5
def errL := -3*s.mix*s.u/s.m +
  s.i^2*(3*s.turn-s.h^3/6*(s.dW*s.m-s.W*s.dM)/s.m^2)

end State
end Cubic

end

/-! ## Exact cancellation of the non-integrable errors -/

section
open Spiral PhaseOrder
namespace Cubic

namespace State
variable {s : State}

namespace Valid
variable (d : s.Valid)
include d

theorem phase_gain : s.G-1=s.i^3*s.gain := by
  have p := d.phase.ne'
  unfold gain G
  field_simp
  ring

theorem mixing : s.p*s.G = -s.v*s.W + s.i*s.mix := by
  unfold mix
  rw [p]
  conv_lhs => rw [d.impact]
  linear_combination -s.v*s.W*d.phase_gain

theorem dilation : s.a-1=s.i^2*s.realErr := by
  have p := d.real
  have h := d.unit
  unfold b k at h
  unfold realErr
  field_simp
  linear_combination h

theorem drift : s.a*s.u+s.b*s.v=s.u+s.i*s.driftErr := by
  unfold b k driftErr
  linear_combination s.u*d.dilation

theorem mass : s.dM+3*s.m-(9/2*s.v^2)*s.W=s.i*s.errM := by
  unfold dM errM
  linear_combination -(9/2)*s.v*d.mixing

theorem position : s.i*s.dW + 3*s.k*s.z*s.P*s.u/s.A=s.i^2*s.errW := by
  unfold dW errW k
  rw [d.drift]
  conv_lhs => rw [d.impact]
  linear_combination -3*s.i*s.z^2*s.P*s.u/s.A*d.phase_gain

theorem transverse : s.dJ - 3*s.k*s.z^2*s.P*s.B*s.u=s.i^2*s.errJ := by
  unfold dJ errJ
  linear_combination 3*s.k*s.z^2*s.P*s.B*s.u*d.phase_gain

theorem angle : s.i*s.dL-3*s.i*s.u*s.v*s.W/s.m +
    s.i^4*(3*s.turn-s.h^3/6*(s.dW*s.m-s.W*s.dM)/s.m^2)=s.i^2*s.errL := by
  unfold dL errL
  linear_combination -3*s.i*s.u/s.m*d.mixing

end Valid
end State
end Cubic

end

/-! ## Differential law for the amplitude, position and transverse coordinate -/

section
open Spiral PhaseOrder
namespace Cubic

/-- A curve in phase time. L is a real lift of the direction of stress. -/
structure Arc where
  P : ℝ
  B : ℝ
  a : ℝ
  A : ℝ → ℝ
  W : ℝ → ℝ
  Y : ℝ → ℝ
  J : ℝ → ℝ
  L : ℝ → ℝ

namespace Arc
variable {k σ t : ℝ} {f : Arc}

def point (f : Arc) (k σ t : ℝ) : State :=
  ⟨shape σ t,slope σ t,t⁻¹,k*t,f.P,f.B,f.a,f.A t,f.W t,f.Y t,f.J t⟩
def m (f : Arc) (t : ℝ) := f.A t^3
def corr (f : Arc) (σ t : ℝ) := f.L t-t⁻¹^3*(shape σ t^3/6*f.W t/f.m t)

theorem scale (f : Arc) (k σ : ℝ) (p : 0<t) : (f.point k σ t).k=k := by
  change k*t*t⁻¹=k
  field_simp

structure Motion (f : Arc) (k σ t : ℝ) : Prop where
  pos : 0<t
  valid : (f.point k σ t).Valid
  dm : HasDerivAt f.m (t⁻¹*(f.point k σ t).dM) t
  dw : HasDerivAt f.W (t⁻¹*(f.point k σ t).dW) t
  dj : HasDerivAt f.J (f.point k σ t).dJ t
  dl : HasDerivAt f.L (t⁻¹*(f.point k σ t).dL) t

namespace Motion
variable (h : f.Motion k σ t)
include h

theorem amp : 0<f.A t := h.valid.pos
theorem positive : 0<f.m t := pow_pos h.amp 3

theorem dm_eq : ∃ x, HasDerivAt f.m x t ∧
    t*x+3*f.m t-(9/2*slope σ t^2)*f.W t=t⁻¹*(f.point k σ t).errM := by
  refine ⟨_,h.dm,?_⟩
  rw [←mul_assoc,mul_inv_cancel₀ h.pos.ne',one_mul]
  exact h.valid.mass

theorem dw_eq : ∃ x, HasDerivAt f.W x t ∧
    x + (3*k^2*t*u σ t)*(f.P/f.A t)=t⁻¹^2*(f.point k σ t).errW := by
  refine ⟨_,h.dw,?_⟩
  have r := h.valid.position
  rw [f.scale k σ h.pos] at r
  change _ + 3*k*(k*t)*f.P*u σ t/f.A t=_ at r
  convert r using 1 <;> try rfl
  change t⁻¹*_+_=t⁻¹*_+_
  ring

theorem dj_eq : ∃ x, HasDerivAt f.J x t ∧
    x - (3*k^3*t^2*u σ t)*(f.P*f.B)=t⁻¹^2*(f.point k σ t).errJ := by
  refine ⟨_,h.dj,?_⟩
  have r := h.valid.transverse
  rw [f.scale k σ h.pos] at r
  change _ - 3*k*(k*t)^2*f.P*f.B*u σ t=_ at r
  convert r using 1 <;> try rfl
  ring

end Motion
end Arc
end Cubic

end

/-! ## A primitive for the angular drift -/

section
open Spiral PhaseOrder
namespace Cubic

namespace Arc
variable {k σ t a b d : ℝ} {f g : Arc}

/-- The cubic primitive removes the leading oscillation of the stress angle. -/
theorem Motion.correct (h : f.Motion k σ t) :
    HasDerivAt (f.corr σ) (t⁻¹^2*(f.point k σ t).errL) t := by
  have d := (((shape_d σ t).pow 3).div_const 6).mul h.dw
  have j := ((hasDerivAt_id' t).inv h.pos.ne').pow 3
  apply (h.dl.sub (j.mul (d.div h.dm h.positive.ne'))).congr_deriv
  let s := f.point k σ t
  have r := h.valid.angle
  change t⁻¹*s.dL-3*t⁻¹*(shape σ t^2/2)*slope σ t*f.W t/f.m t+
    t⁻¹^4*(3*(shape σ t^3/6*f.W t/f.m t)-shape σ t^3/6*
    (s.dW*f.m t-f.W t*s.dM)/f.m t^2)=t⁻¹^2*s.errL at r
  rw [←r]
  simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,Nat.cast_ofNat,s,show (3:ℕ)-1=2 by decide]
  field_simp [h.pos.ne',h.positive.ne']
  ring

end Arc
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.State.Valid.mass
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.State.Valid.position
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.State.Valid.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.State.Valid.angle
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Motion.dm_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Motion.dw_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Motion.dj_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Motion.correct
