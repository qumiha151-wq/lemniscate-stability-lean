import LengthGrowth.LongChords.SampleTransport

/-! # The two Cartesian equations in bending coordinates -/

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

namespace Sample
variable (a₀ : Sample P ε)

theorem tangential (ξ y) :
    a₀.arcSpeed ξ y*a₀.density.mass*a₀.density.pull ξ a₀.density.drift y=
      a₀.arcSpeed ξ y*a₀.density.pull ξ a₀.p y*a₀.density.pull ξ a₀.f y-
      ε*a₀.density.pull ξ a₀.u y*deriv (a₀.density.pull ξ a₀.f) y+
      a₀.density.mass*a₀.sliding ξ y := by
  have v := a₀.density.mp
  have p := a₀.speed (a₀.density.param ξ y)
  have e := a₀.density.positive (a₀.density.param ξ y)
  rw [(a₀.df_label ξ y).deriv]
  simp only [arcSpeed,Density.pull,Density.jac,Density.drift,sliding,F]
  field_simp
  ring

structure Component where
  X : ℝ → ℝ
  T : ℝ → ℝ
  N : ℝ → ℝ
  dx : ∀ x,HasDerivAt X (a₀.ρ x*T x) x
  dt : ∀ x,HasDerivAt T (a₀.ρ x*a₀.u x*N x/ε) x
  dn : ∀ x,HasDerivAt N (-(a₀.ρ x*a₀.u x*T x)/ε) x
  bx : Function.Periodic X P
  bt : Function.Periodic T P
  bn : Function.Periodic N P
  normT : ∀ x,|T x|≤1
  normN : ∀ x,|N x|≤1

structure Bounds (c K : ℝ) : Prop where
  small : ε≤1
  positive : 0<c
  normal : c≤1
  large : 1≤K
  len : a₀.len≤K
  mass : a₀.density.mass≤K
  inverse : 1/a₀.density.mass≤K
  height : ∀ x,|a₀.u x|≤K
  bend : ∀ x,Frenet.bend a₀.u x≤K
  momentum : ∀ x,|a₀.p x|≤K
  stress : ∀ x,c≤Phase.Time.radius (Frenet.bend a₀.u x) (a₀.p x)
  threshold : ∀ x,1/stress2 a₀.u a₀.p x≤K

end Sample

end Label
end Material
end Recovery

end

/-! ## Constructing the bending-coordinate Frenet frame -/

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

namespace Sample
variable {a₀ : Sample P ε} (w : a₀.Component) (h₀ : a₀.Bounds c K)

def Component.axis (ξ : ℝ) : Axis c K ε a₀.density.mass where
  X := a₀.density.pull ξ w.X
  T := a₀.density.pull ξ w.T
  N := a₀.density.pull ξ w.N
  g := a₀.arcSpeed ξ
  u := a₀.density.pull ξ a₀.u
  p := a₀.density.pull ξ a₀.p
  f := a₀.density.pull ξ a₀.f
  q := a₀.density.pull ξ a₀.density.drift
  v := a₀.sliding ξ
  scale := a₀.high
  small := h₀.small
  threshold := h₀.positive
  norm := h₀.normal
  large := h₀.large
  length := (a₀.length ξ).trans_le h₀.len
  mass := a₀.density.mp
  upper := h₀.mass
  lower := h₀.inverse
  cg := a₀.cg ξ
  df := fun x => (a₀.df_label ξ x).differentiableAt
  cf := a₀.cf_label ξ
  loop := a₀.density.periodic ξ w.bx
  pg := a₀.pg ξ
  pu := a₀.density.periodic ξ a₀.pu
  pf := a₀.density.periodic ξ a₀.pf
  pt := a₀.density.periodic ξ w.bt
  pn := a₀.density.periodic ξ w.bn
  pv := a₀.pv ξ
  pq := a₀.density.periodic ξ a₀.density.loop_drift
  du := a₀.du_label ξ
  dp := a₀.dp_label ξ
  dt := by
    intro y
    convert! (w.dt _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  dn := by
    intro y
    convert! (w.dn _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  dx := by
    intro y
    convert! (w.dx _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  density := a₀.mass_local ξ
  tangential := a₀.tangential ξ
  dq := a₀.q_label ξ
  boundT := fun _ => w.normT _
  boundN := fun _ => w.normN _
  boundU := fun _ => h₀.height _
  boundE := fun _ => h₀.bend _
  boundP := fun _ => h₀.momentum _
  positive := fun _ => h₀.stress _
  margin := fun _ => h₀.threshold _

theorem Component.integrals (ξ) :
    (w.axis h₀ ξ).cost=a₀.diss ∧ total (w.axis h₀ ξ).q=0 :=
  ⟨a₀.cost ξ,a₀.density.zero ξ⟩

end Sample

end Label
end Material
end Recovery

end

/-! ## Paired Cartesian coordinates and physical velocity -/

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

namespace Sample
variable {a₀ : Sample P ε} (w : a₀.Component) (h₀ : a₀.Bounds c K)

theorem Component.aligned (z : a₀.Component)
    (ht : ∀ x,z.T x= -w.N x) (hn : ∀ x,z.N x=w.T x)
    (hu : ∀ x,w.T x^2+w.N x^2=1) (ξ) : (w.axis h₀ ξ).Aligned (z.axis h₀ ξ) :=
  ⟨rfl,rfl,fun _ => ht _,fun _ => hn _,fun _ => hu _⟩

theorem Component.velocity (ξ y) :
    (w.axis h₀ ξ).speed y=a₀.density.pull ξ (fun x =>
      -a₀.f x*w.N x+(a₀.ρ x*w.T x)*
        ((a₀.density.defect x-a₀.density.center-a₀.F x)/a₀.density.b x)) y := by
  simp only [Axis.speed,axis,sliding,Density.pull]
  ring

theorem Component.stress (ξ y) :
    (w.axis h₀ ξ).raw y=a₀.density.pull ξ (fun x =>
      bend a₀.u x*w.T x+a₀.p x*w.N x) y := rfl

end Sample
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.tangential
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.Component.integrals
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.Component.aligned
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.Component.velocity
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.Component.stress
