import LengthGrowth.LongChords.StressVariation

/-! # Local work of the effective force -/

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

def radialSlope (R₀ W₁ W₂ : ℝ → ℝ) (x) :=
  (W₁ x*deriv W₁ x+W₂ x*deriv W₂ x)/(2*R₀ x^3)

theorem Moving.radial (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (a : DifferentiableAt ℝ W₁ x) (b : DifferentiableAt ℝ W₂ x) :
    HasDerivAt R₀ (radialSlope R₀ W₁ W₂ x) x := by
  have e : (fun y => shell 0 (W₁ y) (W₂ y))=R₀ := by
    funext y
    simp [d.local_loss.root_eq,magnitude,shell]
  have t := root_grad a b (show 0<shell 0 (W₁ x) (W₂ x) by
    simpa only [congrFun e x] using d.local_loss.data.pos x)
  rw [e,congrFun e x] at t
  exact t

def workFactor (χ W₁ R₀ : ℝ → ℝ) (x z : ℝ) :=
  (deriv χ x*(W₁ x/R₀ x)+χ x*((deriv W₁ x*R₀ x-W₁ x*z)/R₀ x^2))/2

theorem variation_formula (j : ContDiff ℝ 1 χ) (p : 0<m) (a : DifferentiableAt ℝ f x)
    (b : DifferentiableAt ℝ g x) (u : DifferentiableAt ℝ W₁ x)
    (v : HasDerivAt R₀ z x) (r : 0<R₀ x) (t : 0<shell 0 (f x) (g x))
    (w : ∀ᶠ y in 𝓝 x,sensitivity 0 (f y) (g y)=W₁ y/R₀ y/(2*√m)) :
    √m*variation 0 χ f g x=workFactor χ W₁ R₀ x z := by
  have e := (j.differentiable (by decide) x).hasDerivAt.mul
    ((u.hasDerivAt.div v r.ne').div_const (2*√m))
  have h := e.congr_of_eventuallyEq (f₁:=fun y => χ y*sensitivity 0 (f y) (g y))
    (w.mono fun y i => congrArg (χ y*·) i)
  rw [(variation_grad j a b t).unique h]
  rw [Pi.div_apply]
  unfold workFactor
  field_simp
  try ring

theorem Moving.factors (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : ContDiff ℝ 1 χ) :
    ∀ᵐ x ∂clockVol,
      √m*variation 0 χ (deriv X) (deriv V) x=workFactor χ W₁ R₀ x (radialSlope R₀ W₁ W₂ x) ∧
      √m*variation 0 χ (deriv V) (deriv X) x=workFactor χ W₂ R₀ x (radialSlope R₀ W₁ W₂ x) := by
  have q := d.local_loss
  filter_upwards [interior_ae,ae_restrict_of_ae q.first.1.ae_differentiableAt,
    ae_restrict_of_ae q.second.1.ae_differentiableAt,ae_restrict_of_ae d.sq.1.1.ae_differentiableAt,
    ae_restrict_of_ae d.sq.2.1.ae_differentiableAt] with x h a b c e
  have t := Ioo_subset_Icc_self h
  have l := Icc_subset_uIcc t
  have r := d.radial (a l) (b l)
  have v := q.data.pos x
  have p := q.data.mass
  have m₀ : 0<shell 0 (deriv X x) (deriv V x) := by rw [d.rad t];positivity
  have w : ∀ᶠ y in 𝓝 x,y∈Icc 0 1 := Icc_mem_nhds h.1 h.2
  exact ⟨variation_formula j p (c l) (e l) (a l) r v m₀
    (w.mono fun _ i => (d.sens i).1),
    variation_formula j p (e l) (c l) (b l) r v (by rw [flip_shell];exact m₀)
    (w.mono fun _ i => (d.sens i).2)⟩

end Balance
end Material
end Recovery

end

/-! ## Radial and transverse contributions to the spatial work -/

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

def phaseFlux (R₀ W₁ W₂ R Z : ℝ → ℝ) (x) :=
  (W₁ x*R x+W₂ x*Z x)/(2*R₀ x)

theorem split_cost {u v r : ℝ} (p : 0<r) (l : r^4=a^2+b^2) :
    (u*(a/r^2)+v*(b/r^2))^2+(v*(a/r^2)-u*(b/r^2))^2=u^2+v^2 := by
  field_simp
  linear_combination -(u^2+v^2)*l

theorem cost_formula (d : Moving C K m α R₀ W₁ W₂ X V L₁) (χ x) :
    let R := forcePart m α R₀ W₁
    let Z := forcePart m α R₀ W₂
    let z := radialSlope R₀ W₁ W₂ x;
    -(workFactor χ W₁ R₀ x z*R x)-workFactor χ W₂ R₀ x z*Z x=
      -(deriv χ x*phaseFlux R₀ W₁ W₂ R Z x)+
        α/2*(weighted χ R₀ x*squareCost m R₀ W₁ W₂ x) := by
  have p := d.local_loss.data.pos x
  have e := split_cost (u:=deriv W₁ x) (v:=deriv W₂ x) p (stress_norm d.local_loss.root_eq x)
  dsimp only [radialSlope,workFactor,forcePart,response,phaseFlux,weighted,squareCost,
    parallelPart,transversePart]
  rw [show (deriv W₂ x*(W₁ x/R₀ x^2)-deriv W₁ x*(W₂ x/R₀ x^2))^2=_ from
    eq_sub_of_add_eq' e]
  generalize 1/density m R₀ x = D
  field_simp
  ring

def localWork (χ X V R Z : ℝ → ℝ) (m x : ℝ) :=
  -√m*(variation 0 χ (deriv X) (deriv V) x*R x)-
    √m*(variation 0 χ (deriv V) (deriv X) x*Z x)

theorem Moving.cost_eq (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : ContDiff ℝ 1 χ) :
    let R := forcePart m α R₀ W₁
    let Z := forcePart m α R₀ W₂
    localWork χ X V R Z m =ᵐ[clockVol] fun x =>
      -(deriv χ x*phaseFlux R₀ W₁ W₂ R Z x)+α/2*(weighted χ R₀ x*squareCost m R₀ W₁ W₂ x) := by
  filter_upwards [d.factors j] with x h
  dsimp only [localWork]
  rw [neg_mul,←mul_assoc,h.1,←mul_assoc,h.2]
  exact cost_formula d χ x

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.radial
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.factors
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.split_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cost_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.cost_eq
