import LengthGrowth.LongChords.LocalMass

/-! # Exact finite-frequency equations for the stress and velocity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

def bend (u : ℝ → ℝ) (x : ℝ) := u x^2/2
def stress2 (u p : ℝ → ℝ) (x : ℝ) := bend u x^2+p x^2
def forcing (g f u : ℝ → ℝ) (ε : ℝ) (x : ℝ) := g x*(f x^2-ε*u x*f x)

/-- One real projection of the moving frame at fixed physical time. -/
structure Axis (c K ε m : ℝ) where
  X : ℝ → ℝ
  T : ℝ → ℝ
  N : ℝ → ℝ
  g : ℝ → ℝ
  u : ℝ → ℝ
  p : ℝ → ℝ
  f : ℝ → ℝ
  q : ℝ → ℝ
  v : ℝ → ℝ
  scale : 0<ε
  small : ε≤1
  threshold : 0<c
  norm : c≤1
  large : 1≤K
  length : total g≤K
  mass : 0<m
  upper : m≤K
  lower : 1/m≤K
  cg : Continuous g
  df : Differentiable ℝ f
  cf : Continuous (deriv f)
  loop : Periodic X
  pg : Periodic g
  pu : Periodic u
  pf : Periodic f
  pt : Periodic T
  pn : Periodic N
  pv : Periodic v
  pq : Periodic q
  du : ∀ x,HasDerivAt u (g x*p x/ε) x
  dp : ∀ x,HasDerivAt p (g x*(f x-u x*bend u x/ε)) x
  dt : ∀ x,HasDerivAt T (g x*u x*N x/ε) x
  dn : ∀ x,HasDerivAt N (-(g x*u x*T x)/ε) x
  dx : ∀ x,HasDerivAt X (g x*T x) x
  density : ∀ x,g x*(bend u x+ε^2)=m
  tangential : ∀ x,g x*m*q x=g x*p x*f x-ε*u x*deriv f x+m*v x
  dq : ∀ x,HasDerivAt q ((forcing g f u ε x-total (forcing g f u ε))/m) x
  boundT : ∀ x,|T x|≤1
  boundN : ∀ x,|N x|≤1
  boundU : ∀ x,|u x|≤K
  boundE : ∀ x,bend u x≤K
  boundP : ∀ x,|p x|≤K
  positive : ∀ x,c≤Phase.Time.radius (bend u x) (p x)
  margin : ∀ x,1/stress2 u p x≤K

end Frenet
end Recovery

end

/-! ## Stress modulus and its spatial derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

def energy := bend w.u
def square := stress2 w.u w.p
def inverse (x : ℝ) := (w.energy x*w.T x+w.p x*w.N x)/w.square x
def rotated (x : ℝ) := (w.energy x*w.N x-w.p x*w.T x)/w.square x
def leftFactor (x : ℝ) := (w.N x-2*w.p x*w.inverse x)/w.square x
def rightFactor (x : ℝ) := (-w.T x-2*w.p x*w.rotated x)/w.square x
def tangent (x : ℝ) := w.g x*w.T x
def stress (x : ℝ) := m*w.inverse x
def corrector (x : ℝ) := -w.u x*w.rotated x
def residual (x : ℝ) := ε*w.g x*(w.u x*w.f x*w.rightFactor x-ε*w.inverse x)
def U₀ (x : ℝ) := -(w.g x*((3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x)*w.f x)/m
def U₁ (x : ℝ) := w.u x*w.T x*w.f x/m
def speed (x : ℝ) := -w.f x*w.N x+w.v x*w.T x
def cost := total (fun x => w.g x*w.f x^2)

theorem cu : Continuous w.u := continuous_iff_continuousAt.mpr fun x => (w.du x).continuousAt
theorem cp : Continuous w.p := continuous_iff_continuousAt.mpr fun x => (w.dp x).continuousAt
theorem ct : Continuous w.T := continuous_iff_continuousAt.mpr fun x => (w.dt x).continuousAt
theorem cn : Continuous w.N := continuous_iff_continuousAt.mpr fun x => (w.dn x).continuousAt
theorem ce : Continuous w.energy := (w.cu.pow 2).div_const _
theorem cs : Continuous w.square := (w.ce.pow 2).add (w.cp.pow 2)
theorem ps (x) : 0<w.square x :=
  Real.sqrt_pos.mp (show 0<√(stress2 w.u w.p x) from w.threshold.trans_le (w.positive x))
theorem pg' (x) : 0<w.g x :=
  pos_of_mul_pos_left ((w.density x).trans_gt w.mass) (by unfold bend;positivity)

theorem measure : Mass.Density c K ε m w.g w.u w.p :=
  ⟨w.scale,w.threshold,w.norm,w.large,w.cg,w.cp,fun x => (w.pg' x).le,
    w.boundU,w.boundP,fun x => Mass.stress_lower (w.positive x),w.du,w.density⟩

theorem dE (x) : HasDerivAt w.energy (w.g x*w.u x*w.p x/ε) x := by
  convert! ((w.du x).pow 2).div_const 2 using 1
  norm_num
  ring

theorem dS (x) : HasDerivAt w.square (2*w.g x*w.p x*w.f x) x := by
  convert! ((w.dE x).pow 2).add ((w.dp x).pow 2) using 1
  norm_num
  unfold energy
  ring

end Axis
end Frenet
end Recovery

end

/-! ## Differentiating the stress and its inverse -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

theorem dw (x) : HasDerivAt (fun y => w.energy y*w.T y+w.p y*w.N y)
    (w.g x*w.f x*w.N x) x := by
  convert! ((w.dE x).mul (w.dt x)).add ((w.dp x).mul (w.dn x)) using 1
  unfold energy
  ring

theorem dj (x) : HasDerivAt (fun y => w.energy y*w.N y-w.p y*w.T y)
    (-(w.g x*w.f x*w.T x)) x := by
  convert! ((w.dE x).mul (w.dn x)).sub ((w.dp x).mul (w.dt x)) using 1
  unfold energy
  ring

theorem dA (x) : HasDerivAt w.inverse (w.g x*w.f x*w.leftFactor x) x := by
  convert! (w.dw x).div (w.dS x) (w.ps x).ne' using 1
  unfold leftFactor inverse
  have e := w.ps x
  field_simp

theorem dL (x) : HasDerivAt w.rotated (w.g x*w.f x*w.rightFactor x) x := by
  convert! (w.dj x).div (w.dS x) (w.ps x).ne' using 1
  unfold rightFactor rotated
  have e := w.ps x
  field_simp

theorem dV (x) : HasDerivAt w.stress (m*(w.g x*w.f x*w.leftFactor x)) x :=
  (w.dA x).const_mul m

theorem dB (x) : HasDerivAt w.corrector
    (-(w.g x*w.p x/ε)*w.rotated x+(-w.u x)*(w.g x*w.f x*w.rightFactor x)) x :=
  (w.du x).neg.mul (w.dL x)

theorem dU (x) : HasDerivAt w.U₁
    (((w.g x*w.p x/ε*w.T x+w.u x*(w.g x*w.u x*w.N x/ε))*w.f x+
      w.u x*w.T x*deriv w.f x)/m) x :=
  (((w.du x).mul (w.dt x)).mul (w.df x).hasDerivAt).div_const m

end Axis
end Frenet
end Recovery

end

/-! ## Exact decomposition of the tangent and the physical velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

theorem decomposition (x) : w.energy x*w.inverse x-w.p x*w.rotated x=w.T x := by
  have h := w.ps x
  unfold inverse rotated
  field_simp
  change _=_*(w.energy x^2+w.p x^2)
  ring

theorem exact_tangent (x) : w.tangent x=w.stress x+ε*deriv w.corrector x+w.residual x := by
  have k := congrArg (fun r => r*w.inverse x) (w.density x)
  have l := congrArg (fun r => w.g x*r) (w.decomposition x)
  have z := w.scale
  rw [(w.dB x).deriv]
  unfold tangent stress residual
  rw [show ε*(-(w.g x*w.p x/ε)*w.rotated x+-w.u x*(w.g x*w.f x*w.rightFactor x))=
    -w.g x*w.p x*w.rotated x-ε*w.u x*(w.g x*w.f x*w.rightFactor x) by field_simp;ring]
  unfold energy at *
  linarith only [k,l]

theorem exact_velocity (x) : w.speed x=w.q x*w.tangent x+w.U₀ x+ε*deriv w.U₁ x := by
  have k := congrArg (fun r => r*w.N x*w.f x) (w.density x)
  have l := congrArg (fun r => r*w.T x) (w.tangential x)
  have z := w.mass
  have y := w.scale
  rw [(w.dU x).deriv]
  unfold speed tangent U₀ energy bend
  unfold bend at k
  field_simp
  linarith only [k,l]

end Axis
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.measure
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dS
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dw
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dj
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dV
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dB
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dU
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.decomposition
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.exact_tangent
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.exact_velocity
