import LengthGrowth.LongChords.BendingTransport

/-! # Material variables and change of label -/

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

structure Sample (P ε : ℝ) where
  ρ : ℝ → ℝ
  u : ℝ → ℝ
  p : ℝ → ℝ
  f : ℝ → ℝ
  period : 0<P
  high : 0<ε
  cr : Continuous ρ
  speed : ∀ x,0<ρ x
  du : ∀ x,HasDerivAt u (ρ x*p x/ε) x
  dp : ∀ x,HasDerivAt p (ρ x*(f x-u x*bend u x/ε)) x
  df : Differentiable ℝ f
  cf : Continuous (deriv f)
  pr : Function.Periodic ρ P
  pu : Function.Periodic u P
  pp : Function.Periodic p P
  pf : Function.Periodic f P
  pdf : Function.Periodic (deriv f) P

namespace Sample
variable (a₀ : Sample P ε)

def mu (x : ℝ) := bend a₀.u x+ε^2
def F (x : ℝ) := a₀.p x*a₀.f x-ε*a₀.u x*(deriv a₀.f x/a₀.ρ x)
def len := prim a₀.ρ P
def diss := prim (fun x => a₀.ρ x*a₀.f x^2) P

theorem cu : Continuous a₀.u := continuous_iff_continuousAt.mpr fun x => (a₀.du x).continuousAt
theorem cp : Continuous a₀.p := continuous_iff_continuousAt.mpr fun x => (a₀.dp x).continuousAt

theorem cF : Continuous a₀.F :=
  (a₀.cp.mul a₀.df.continuous).sub ((continuous_const.mul a₀.cu).mul
    (a₀.cf.div a₀.cr (fun x => (a₀.speed x).ne')))

theorem pF : Function.Periodic a₀.F P := by
  intro x
  simp only [F,a₀.pu x,a₀.pp x,a₀.pf x,a₀.pdf x,a₀.pr x]

def density : Density P where
  b := fun x => a₀.ρ x*a₀.mu x
  h := forcing a₀.ρ a₀.f a₀.u ε
  period := a₀.period
  cb := a₀.cr.mul (((a₀.cu.pow 2).div_const _).add continuous_const)
  ch := a₀.cr.mul ((a₀.df.continuous.pow 2).sub
    ((continuous_const.mul a₀.cu).mul a₀.df.continuous))
  positive := by
    intro x
    have p := a₀.speed x
    have h := a₀.high
    unfold mu bend
    positivity
  loop := by intro x;simp only [mu,bend,a₀.pr x,a₀.pu x]
  repeatH := by intro x;simp only [forcing,a₀.pr x,a₀.pu x,a₀.pf x]

def arcSpeed (ξ y) := a₀.density.pull ξ a₀.ρ y*a₀.density.jac ξ y
def sliding (ξ y) :=
  a₀.density.pull ξ (fun x =>
    a₀.ρ x*((a₀.density.defect x-a₀.density.center-a₀.F x)/a₀.density.b x)) y

end Sample

end Label
end Material
end Recovery

end

/-! ## Length and dissipation under the normalized label -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f arcSpeed q l Z X sliding B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Sample
variable (a₀ : Sample P ε)

theorem cg (ξ) : Continuous (a₀.arcSpeed ξ) :=
  (a₀.cr.comp (a₀.density.cp ξ)).mul (a₀.density.cj ξ)
theorem gp (ξ y) : 0<a₀.arcSpeed ξ y := mul_pos (a₀.speed _) (a₀.density.jp _ _)

theorem pg (ξ) : Periodic (a₀.arcSpeed ξ) := by
  intro x
  rw [arcSpeed,arcSpeed,a₀.density.periodic ξ a₀.pr x,a₀.density.cj_loop ξ x]

theorem pv (ξ) : Periodic (a₀.sliding ξ) := by
  apply a₀.density.periodic
  intro x
  simp only [a₀.pr x,a₀.density.defect_loop x,a₀.pF x,a₀.density.loop x]

theorem length (ξ) : total (a₀.arcSpeed ξ)=a₀.len :=
  a₀.density.pull_total ξ a₀.cr a₀.pr

theorem cost (ξ) :
    total (fun y => a₀.arcSpeed ξ y*(a₀.density.pull ξ a₀.f y)^2)=a₀.diss := by
  have c : Continuous (fun x => a₀.ρ x*a₀.f x^2) :=
    a₀.cr.mul (a₀.df.continuous.pow 2)
  have l : Function.Periodic (fun x => a₀.ρ x*a₀.f x^2) P :=
    fun x => by simp only [a₀.pr x,a₀.pf x]
  rw [diss,←a₀.density.pull_total ξ c l]
  congr 1
  funext y
  simp only [arcSpeed,Density.pull]
  ring

theorem mass_local (ξ y) :
    a₀.arcSpeed ξ y*(bend (a₀.density.pull ξ a₀.u) y+ε^2)=a₀.density.mass := by
  have b : a₀.density.b (a₀.density.param ξ y)≠0 := (a₀.density.positive _).ne'
  let x := a₀.density.param ξ y
  change a₀.ρ x*(a₀.density.mass/a₀.density.b x)*a₀.mu x=_
  have m : a₀.density.b x=a₀.ρ x*a₀.mu x := rfl
  rw [mul_comm (a₀.ρ x),mul_assoc,←m,div_mul_cancel₀ _ b]

theorem forcing_total (ξ) :
    total (forcing (a₀.arcSpeed ξ) (a₀.density.pull ξ a₀.f) (a₀.density.pull ξ a₀.u) ε)=
      a₀.density.loss := by
  rw [Density.loss,←a₀.density.pull_total ξ a₀.density.ch a₀.density.repeatH]
  congr 1
  funext y
  simp only [forcing,arcSpeed,Density.pull]
  change _=forcing a₀.ρ a₀.f a₀.u ε (a₀.density.param ξ y)*_
  rw [forcing]
  ring

end Sample

end Label
end Material
end Recovery

end

/-! ## Transport of the space derivatives and flux balance -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f arcSpeed q l Z X sliding B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Sample
variable (a₀ : Sample P ε)

theorem du_label (ξ y) : HasDerivAt (a₀.density.pull ξ a₀.u)
    (a₀.arcSpeed ξ y*a₀.density.pull ξ a₀.p y/ε) y := by
  convert! (a₀.du _).comp y (a₀.density.dp ξ y) using 1
  simp only [arcSpeed,Density.pull]
  ring

theorem dp_label (ξ y) : HasDerivAt (a₀.density.pull ξ a₀.p)
    (a₀.arcSpeed ξ y*(a₀.density.pull ξ a₀.f y-a₀.density.pull ξ a₀.u y*
      bend (a₀.density.pull ξ a₀.u) y/ε)) y := by
  convert! (a₀.dp _).comp y (a₀.density.dp ξ y) using 1
  simp only [arcSpeed,Density.pull,bend]
  ring

theorem df_label (ξ y) : HasDerivAt (a₀.density.pull ξ a₀.f)
    (a₀.density.pull ξ (deriv a₀.f) y*a₀.density.jac ξ y) y :=
  (a₀.df _).hasDerivAt.comp y (a₀.density.dp ξ y)

theorem cf_label (ξ) : Continuous (deriv (a₀.density.pull ξ a₀.f)) := by
  rw [show deriv (a₀.density.pull ξ a₀.f)=_ from funext fun y => (a₀.df_label ξ y).deriv]
  exact (a₀.cf.comp (a₀.density.cp ξ)).mul (a₀.density.cj ξ)

theorem q_label (ξ y) : HasDerivAt (a₀.density.pull ξ a₀.density.drift)
    ((forcing (a₀.arcSpeed ξ) (a₀.density.pull ξ a₀.f) (a₀.density.pull ξ a₀.u) ε y-
      total (forcing (a₀.arcSpeed ξ) (a₀.density.pull ξ a₀.f) (a₀.density.pull ξ a₀.u) ε))/
        a₀.density.mass) y := by
  rw [a₀.forcing_total]
  apply (a₀.density.flux ξ y).congr_deriv
  change (forcing a₀.ρ a₀.f a₀.u ε (a₀.density.param ξ y)*_-_)/_=_
  simp only [forcing,arcSpeed,Density.pull]
  ring

end Sample

end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.cF
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.pF
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.length
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.mass_local
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.forcing_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.du_label
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.dp_label
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.q_label
