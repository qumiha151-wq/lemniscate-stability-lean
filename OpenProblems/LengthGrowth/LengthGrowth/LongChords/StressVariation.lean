import LengthGrowth.LongChords.ActiveRate

/-! # Phase sensitivity in the recovered stress variables -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

theorem root_grad (i : DifferentiableAt ℝ f x) (j : DifferentiableAt ℝ g x)
    (p : 0<shell 0 (f x) (g x)) :
    HasDerivAt (fun y => shell 0 (f y) (g y))
      ((f x*deriv f x+g x*deriv g x)/(2*shell 0 (f x) (g x)^3)) x := by
  have r := ((i.hasDerivAt.pow 2).add (j.hasDerivAt.pow 2)).add_const ((0:ℝ)^2)
  simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at r
  have u : 0<f x^2+g x^2+(0:ℝ)^2 := (shell_pow 0 (f x) (g x)) ▸ pow_pos p 4
  have t := (r.sqrt u.ne').sqrt (Real.sqrt_pos.mpr u).ne'
  convert t using 1
  · rfl
  change _ = (2*f x*deriv f x+2*g x*deriv g x)/(2*√(f x^2+g x^2+(0:ℝ)^2))/(2*shell 0 (f x) (g x))
  rw [←shell_sq]
  field_simp

theorem variation_grad (j : ContDiff ℝ 1 χ) (a : DifferentiableAt ℝ f x)
    (b : DifferentiableAt ℝ g x) (p : 0<shell 0 (f x) (g x)) :
    HasDerivAt (fun y => χ y*sensitivity 0 (f y) (g y)) (variation 0 χ f g x) x := by
  apply (j.differentiable (by decide) x).hasDerivAt.mul
  have v := a.hasDerivAt.div (((root_grad a b p).pow 3).const_mul 2)
    (show 2*shell 0 (f x) (g x)^3≠0 by positivity)
  convert v using 1
  · rfl
  simp only [Pi.pow_apply,col,side,factor,coeff,flip_shell 0 (g x) (f x),
    Nat.cast_ofNat,show 3-1=2 by decide]
  field_simp
  ring

end Balance
end Material
end Recovery

end

/-! ## The shell, its sensitivity and excess in stress variables -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

theorem Moving.rad (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : x∈Icc 0 1) :
    shell 0 (deriv X x) (deriv V x)=√m/R₀ x := by
  have p := d.local_loss.data.pos x
  have r := d.band.mpos
  rw [shell,d.length j,zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.sqrt_sq (by positivity),
    Real.sqrt_div r.le,Real.sqrt_sq p.le]

theorem Moving.sens (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : x∈Icc 0 1) :
    sensitivity 0 (deriv X x) (deriv V x)=W₁ x/R₀ x/(2*√m) ∧
    sensitivity 0 (deriv V x) (deriv X x)=W₂ x/R₀ x/(2*√m) := by
  have p := d.local_loss.data.pos x
  have r := d.band.mpos
  have f (a : ℝ) : m*a/R₀ x^4/(2*(√m/R₀ x)^3)=a/R₀ x/(2*√m) := by
    field_simp
    rw [Real.sq_sqrt r.le]
    ring
  unfold sensitivity
  rw [flip_shell 0 (deriv V x),d.rad j,d.dx j,d.dy j]
  exact ⟨f _,f _⟩

def weighted (χ R₀ : ℝ → ℝ) (x) := χ x/R₀ x

theorem Moving.excess (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : Continuous χ) :
    field (tangentExcess 0 χ X V)=(-√m/2) • field (weighted χ R₀) := by
  have i := d.local_loss.data
  have a : Continuous (tangentExcess 0 χ X V) :=
    (excess_joint d j).comp (continuous_const.prodMk continuous_id)
  have e : Continuous (weighted χ R₀) := j.div i.root fun x => (i.pos x).ne'
  ext y
  rw [field_eq a.continuousOn,ContinuousMap.smul_apply,field_eq e.continuousOn,smul_eq_mul]
  have l := y.property
  have p := i.pos y
  have r := i.mass
  rw [tangentExcess,tangentWork,fine,tilt,(d.sens l).1,(d.sens l).2,d.rad l,
    d.dx l,d.dy l,tangent,tangent,weighted]
  field_simp
  simp only [Real.sq_sqrt r.le]
  linear_combination -χ y*m*(stress_norm d.local_loss.root_eq y)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.root_grad
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_grad
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.rad
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.sens
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.excess
