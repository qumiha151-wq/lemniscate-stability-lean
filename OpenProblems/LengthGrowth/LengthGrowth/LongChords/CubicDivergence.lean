import LengthGrowth.LongChords.TranslationProjection

/-! # Cubic variation as a material divergence -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

/-- Scaled force-gradient flux. Here r is ε times the arclength derivative of f. -/
def B₀ (u p f r h h' : ℝ) :=
  -3*u^2*h*r+(6*u*p*h+2*u^3*h')*f
def C₀ (ε u h : ℝ) := u^2*(u^2/2+3*ε^2)*h

def A₀ (u p h h' h'' : ℝ) :=
  (u^4-6*p^2)*h-12*u^2*p*h'-2*u^4*h''

def R₂ (u h φ : ℝ) := -6*u*h*φ
def R₁ (ε a u p h h' φ' φ'' : ℝ) :=
  -a*(4*u*(u^2+3*ε^2)*p*h+u^3*(3*u^2/2+5*ε^2)*h')*φ'-
    ε*a^2*(u^2/2+ε^2)*C₀ ε u h*φ''
def Rq (u h φ' : ℝ) := -u^3*h*φ'
def error (ε a u p f h h' φ φ' φ'' q : ℝ) :=
  R₂ u h φ*f^2+R₁ ε a u p h h' φ' φ''*f+Rq u h φ'*q

def main (u p f h h' h'' φ : ℝ) := A₀ u p h h' h''*f*φ
def flux (ε a u p f r h h' φ φ' : ℝ) :=
  B₀ u p f r h h'*φ+ε*a*C₀ ε u h*f*φ'
def time (ε a u p f r r' h h' φ φ' q : ℝ) :=
  (-3*u^2*h*r'-2*u^4*h*f-u^3*h'*r)*φ+ε*u^3*h*φ'*(a*(p*f-u*r)-q)

theorem normalized (x w S : ℝ) (v : Jet) (z : Pair) (i : S*x=u^2/2) (j : S*w=p) (l : x^2+w^2=1) :
    A₀ u p (v.h z) (v.d z) (v.dd z)=
      2*S^2*v.coeff x w z := by
  unfold A₀ Jet.coeff
  have k := congrArg (fun y : ℝ => y^2) i
  rw [←j]
  linear_combination (-4*v.h z+8*v.dd z)*k + 24*(v.d z)*S*w*i - 6*S^2*v.h z*l

end Cubic
end Label
end Material
end Recovery

end

/-! ## Spatial divergence in the scaled derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

variable {u₀ p₀ f₀ r₀ h₀ h₁ φ₀ φ₁ ρ₀ y₀ : ℝ → ℝ}

theorem spatial {b : ℝ}
    (du : HasDerivAt u₀ (b*p) x)
    (dp : HasDerivAt p₀ (b*(ε*f-u^3/2)) x)
    (df : HasDerivAt f₀ (b*r) x)
    (dr : HasDerivAt r₀ (b*r') x)
    (dh : HasDerivAt h₀ (b*(u*h')) x)
    (dk : HasDerivAt h₁ (b*(u*h'')) x)
    (dφ : HasDerivAt φ₀ (b*(ε*a*(u^2/2+ε^2)*φ')) x)
    (dψ : HasDerivAt φ₁ (b*(ε*a*(u^2/2+ε^2)*φ'')) x)
    (eu : u₀ x=u) (ep : p₀ x=p) (ef : f₀ x=f) (er : r₀ x=r)
    (eh : h₀ x=h) (ek : h₁ x=h') (eφ : φ₀ x=φ) (eψ : φ₁ x=φ') :
    HasDerivAt (fun y => flux ε a (u₀ y) (p₀ y) (f₀ y) (r₀ y) (h₀ y) (h₁ y) (φ₀ y) (φ₁ y))
      (b*(time ε a u p f r r' h h' φ φ' q-
        (main u p f h h' h'' φ+ε*error ε a u p f h h' φ φ' φ'' q))) x := by
  have dB := (((((du.pow 2).const_mul (-3)).mul dh).mul dr).add
    (((((du.const_mul 6).mul dp).mul dh).add (((du.pow 3).const_mul 2).mul dk)).mul df))
  have dC := ((du.pow 2).mul (((du.pow 2).div_const 2).add_const (3*ε^2))).mul dh
  apply ((dB.mul dφ).add ((((dC.const_mul (ε*a)).mul df).mul dψ))).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,eu,ep,ef,er,eh,ek,eφ,eψ,
    time,main,A₀,error,R₂,R₁,Rq,C₀]
  ring

end Cubic
end Label
end Material
end Recovery

end

/-! ## Temporal product rule for the cubic moment -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

variable {u₀ h₀ φ₀ ρ₀ : ℝ → ℝ}

theorem temporal (pos : 0<ε)
    (dv : HasDerivAt ρ₀ (ρ*u*f/ε) t)
    (du : HasDerivAt u₀ (-(r'+u^2*f)/ε) t)
    (dh : HasDerivAt h₀ (-r*h'/ε) t)
    (dφ : HasDerivAt φ₀ (φ'*(a*(p*f-u*r)-q)) t)
    (ev : ρ₀ t=ρ) (eu : u₀ t=u) (eh : h₀ t=h) (eφ : φ₀ t=φ) :
    HasDerivAt (fun s => ε*ρ₀ s*u₀ s^3*h₀ s*φ₀ s)
      (ρ*time ε a u p f r r' h h' φ φ' q) t := by
  apply ((((dv.const_mul ε).mul (du.pow 3)).mul dh).mul dφ).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,ev,eu,eh,eφ,time]
  field_simp
  ring

end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.normalized
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.spatial
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.temporal
