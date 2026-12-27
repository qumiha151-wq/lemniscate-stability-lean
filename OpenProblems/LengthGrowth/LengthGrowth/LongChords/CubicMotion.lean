import LengthGrowth.LongChords.CubicBudget

/-! # Material derivatives along the actual geometric flow -/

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

variable {B : ℝ}

open Geometry
variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)

def speedJet (γ : ℝ → ℂ) := arcDerivative γ (force γ)
def forceRate (γ : ℝ → ℂ) (K x : ℝ) := scale K*speedJet γ x
def forceSecond (γ : ℝ → ℂ) (K x : ℝ) :=
  (scale K)^2/(speed γ x/K)*deriv (speedJet γ) x

theorem rate₁ (c₀ : PeriodicRegularPosition) (pos : 0<K) (x) :
    HasDerivAt (Geometry.sample c₀ pos).f
      ((Geometry.sample c₀ pos).ρ x/scale K*forceRate c₀.position K x) x := by
  have h := force_smooth c₀.smooth c₀.regular
  have p := hasDerivAt_speed_smul_arcDerivative c₀.regular (h.differentiable (by simp)) x
  apply (p.div_const K).congr_deriv
  simp only [Geometry.sample,forceRate,speedJet,smul_eq_mul,scale]
  field_simp

theorem rate₂ (c₀ : PeriodicRegularPosition) (pos : 0<K) (x) :
    HasDerivAt (forceRate c₀.position K)
      ((Geometry.sample c₀ pos).ρ x/scale K*forceSecond c₀.position K x) x := by
  have h : ContDiff ℝ ∞ (speedJet c₀.position) :=
    arcDerivative_smooth c₀.smooth c₀.regular (force_smooth c₀.smooth c₀.regular)
  apply (((h.differentiable (by simp)) x).hasDerivAt.const_mul (scale K)).congr_deriv
  have r := speed_pos c₀.regular x
  simp only [Geometry.sample,forceSecond,scale]
  field_simp

def row (t : ℝ) : Row p₀.shape.period (scale K) where
  sample := dataAt p₀ t
  lane := lane p₀ l₀ t
  offset := (path a₁).offset t
  gradF := forceRate (curveAt p₀ t).position K
  next := forceSecond (curveAt p₀ t).position K
  first := rate₁ (curveAt p₀ t) p₀.zoom
  second := rate₂ (curveAt p₀ t) p₀.zoom
  periodic := by
    let c₀ := curveAt p₀ t
    have per := arcDerivative_periodic c₀.smooth c₀.periodic
      ((force_smooth c₀.smooth c₀.regular).differentiable (by simp)) (force_periodic c₀.smooth c₀.regular c₀.periodic)
    intro x
    exact congrArg (fun y => scale K*y) (per x)
  cont := by
    let c₀ := curveAt p₀ t
    have c := speed_smooth c₀.smooth c₀.regular
    have h := arcDerivative_smooth c₀.smooth c₀.regular (force_smooth c₀.smooth c₀.regular)
    exact (continuous_const.div (c.continuous.div_const K)
      (fun x => (div_pos (speed_pos c₀.regular x) p₀.zoom).ne')).mul
        (h.continuous_deriv (by simp))

end Cubic
end Label
end Material
end Recovery

end

/-! ## Time rates of the material speed and curvature -/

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

variable {B : ℝ}

open Geometry
variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)

theorem rho_t (i : 0<t) (x) :
    HasDerivAt (fun s => (row a₁ l₀ s).sample.ρ x)
      ((row a₁ l₀ t).sample.ρ x*(row a₁ l₀ t).sample.u x*(row a₁ l₀ t).sample.f x/scale K) t := by
  let d := p₀.shape.interior
  have h := d.speed_time_hasDerivAt (t:=t) i x
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f:=fun s => speed (d.position s) x/K) ?_
  · apply (h.div_const K).congr_deriv
    have p := p₀.zoom
    rw [(d.arcTurn_frameRate p₀.flow i x).2]
    simp only [row,dataAt,Geometry.sample,curveAt,regularPositionAt,max_eq_right i.le,d,
      ForwardImmersion.interior,scale]
    field_simp
  · filter_upwards [Ioi_mem_nhds i] with s e
    simp only [row,dataAt,Geometry.sample,curveAt,regularPositionAt,max_eq_right (show 0<s from e).le]
    rfl

theorem u_t (i : 0<t) (x) :
    HasDerivAt (fun s => (row a₁ l₀ s).sample.u x)
      (-((row a₁ l₀ t).next x+(row a₁ l₀ t).sample.u x^2*(row a₁ l₀ t).sample.f x)/scale K) t := by
  let d := p₀.shape.interior
  have h := d.curvature_time_hasDerivAt (t:=t) i x
  have j : d.velocityGradientNormal t=fun y => -speedJet (d.position t) y :=
    funext fun y => (d.arcTurn_frameRate p₀.flow i y).1
  have s := d.position_slice_smooth (t:=t) i
  have r := d.immersion t i
  have c := arcDerivative_smooth s r (force_smooth s r)
  have q : deriv (d.velocityGradientNormal t) x= -deriv (speedJet (d.position t)) x := by
    rw [j];exact ((c.differentiable (by simp) x).hasDerivAt.neg).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f:=fun s => curvature (d.position s) x/K) ?_
  · apply (h.div_const K).congr_deriv
    have p := p₀.zoom
    have w := speed_pos (p₀.shape.immersion t i.le) x
    rw [q,(d.arcTurn_frameRate p₀.flow i x).2]
    simp only [row,dataAt,Geometry.sample,curveAt,regularPositionAt,max_eq_right i.le,d,
      ForwardImmersion.interior,forceSecond,scale]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds i] with s e
    simp only [row,dataAt,Geometry.sample,curveAt,regularPositionAt,max_eq_right (show 0<s from e).le]
    rfl

end Cubic
end Label
end Material
end Recovery

end

/-! ## Turning of the actual frame and moving angle test -/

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

variable {B : ℝ}

open Geometry
variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)

theorem angle_t (i : 0<t) (x) :
    Rotates (fun s => (row a₁ l₀ s).angle x) (-(row a₁ l₀ t).gradF x/scale K) t := by
  let d := p₀.shape.interior
  let G := fun s => (l₀.L (tangent (d.position s) x),l₀.L (normal (d.position s) x))
  have j : (fun s => (row a₁ l₀ s).angle x) =ᶠ[𝓝 t] G := by
    filter_upwards [Ioi_mem_nhds i] with s u
    simp only [Row.angle,row,lane,component,curveAt,regularPositionAt,max_eq_right (show 0<s from u).le]
    rfl
  have q : -(row a₁ l₀ t).gradF x/scale K=d.velocityGradientNormal t x := by
    have k := p₀.zoom
    rw [(d.arcTurn_frameRate p₀.flow i x).1]
    simp only [row,curveAt,regularPositionAt,max_eq_right i.le,d,ForwardImmersion.interior,
      forceRate,speedJet,scale]
    field_simp
  rw [q]
  have z := j.eq_of_nhds
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq
      (f:=fun s => (G s).1) _ (j.mono (fun s v => congrArg Prod.fst v))
    apply (l₀.L.hasFDerivAt.comp_hasDerivAt t (d.tangent_time_hasDerivAt i x)).congr_deriv
    dsimp only
    rw [z,←Complex.real_smul,map_smul,smul_eq_mul]
  · apply HasDerivAt.congr_of_eventuallyEq
      (f:=fun s => (G s).2) _ (j.mono (fun s v => congrArg Prod.snd v))
    apply (l₀.L.hasFDerivAt.comp_hasDerivAt t (d.normal_time_hasDerivAt i x)).congr_deriv
    dsimp only
    rw [z,neg_mul,map_neg,←Complex.real_smul,map_smul,smul_eq_mul,neg_mul]

theorem forward_t (i : 0<t) (x) : HasDerivAt (fun s => (row a₁ l₀ s).labelY x)
    ((row a₁ l₀ t).invM*((row a₁ l₀ t).sample.p x*(row a₁ l₀ t).sample.f x-
      (row a₁ l₀ t).sample.u x*(row a₁ l₀ t).gradF x)-
      (row a₁ l₀ t).sample.density.drift x) t := by
  apply ((path a₁).temporal i x).congr_deriv
  rw [←(row a₁ l₀ t).current]
  change ((row a₁ l₀ t).sample.F x-(row a₁ l₀ t).sample.density.defect x+
    (row a₁ l₀ t).sample.density.center)/(row a₁ l₀ t).sample.density.mass=_
  unfold Row.invM Density.drift
  ring

theorem density_rate (i : 0<t) (x) :
    HasDerivAt (fun s => (row a₁ l₀ s).density k₀ w x) ((row a₁ l₀ t).timeTerm k₀ w x) t := by
  have k := k₀.first (angle_t a₁ l₀ i x)
  rw [div_mul_eq_mul_div] at k
  exact temporal (row a₁ l₀ t).sample.high (rho_t a₁ l₀ i x) (u_t a₁ l₀ i x)
    k ((w.first _).comp t (forward_t a₁ l₀ i x)) rfl rfl rfl rfl

end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.row
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.rho_t
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.u_t
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.angle_t
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.forward_t
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.density_rate
