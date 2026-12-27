import LengthGrowth.LongChords.PhysicalAnnulus

/-! # The material flux identity for actual normal flows -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

def densityB (γ : ℝ → ℂ) (K x : ℝ) :=
  speed γ x/K*((curvature γ x/K)^2/2+(scale K)^2)
def densityH (γ : ℝ → ℂ) (K x : ℝ) :=
  speed γ x/K*((force γ x/K)^2-scale K*(curvature γ x/K)*(force γ x/K))
def current (γ : ℝ → ℂ) (K x : ℝ) :=
  (curvatureGradient γ x*force γ x-curvature γ x*arcDerivative γ (force γ) x)/K^3

theorem current_eq : (sample r₀ k₀).F=current r₀.position K := by
  funext x
  have e := speed_pos r₀.regular x
  simp only [Sample.F,sample,current,deriv_div_const,scale,arcDerivative,smul_eq_mul]
  field_simp

theorem current_smooth (K : ℝ) : ContDiff ℝ ∞ (current r₀.position K) := by
  have a := r₀.smooth
  have b := r₀.regular
  have f := force_smooth a b
  exact (((curvatureGradient_smooth a b).mul f).sub
    ((curvature_smooth a b).mul (arcDerivative_smooth a b f))).div_const _

theorem current_deriv (K x : ℝ) : deriv (current r₀.position K) x=
    (speed r₀.position x*curvatureSecond r₀.position x*force r₀.position x-
      curvature r₀.position x*deriv (arcDerivative r₀.position (force r₀.position)) x)/K^3 := by
  have a := r₀.smooth
  have b := r₀.regular
  have f := force_smooth a b
  have h := hasDerivAt_speed_smul_arcDerivative b (f.differentiable (by simp)) x
  have j := ((arcDerivative_smooth a b f).differentiable (by simp) x).hasDerivAt
  apply HasDerivAt.deriv
  apply ((((curvatureGradient_hasDerivAt a b x).mul h).sub
    ((curvature_hasDerivAt a b x).mul j)).div_const (K^3)).congr_deriv
  rw [smul_eq_mul]
  ring

end Geometry
end Label
end Material
end Recovery

end

/-! ## Balance at an arbitrary material point -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

variable (p : Flow T K M)

theorem balance_point (i : 0<t) (x) :
    deriv (fun r => densityB (p.shape.position r) K x) t=
      deriv (current (p.shape.position t) K) x-densityH (p.shape.position t) K x := by
  let q := p.shape.interior
  have a : t∈Ioi (0:ℝ) := i
  let g := q.position t
  have hf : q.IsNormalFEF := p.flow
  have b := q.curvature_time_hasDerivAt a x
  have s := q.speed_time_hasDerivAt a x
  have v := (s.div_const K).mul ((((b.div_const K).pow 2).div_const 2).add_const ((scale K)^2))
  have d : deriv (q.velocityGradientNormal t) x= -deriv (arcDerivative g (force g)) x := by
    have h : q.velocityGradientNormal t=fun y => -arcDerivative g (force g) y :=
      funext fun y => (q.arcTurn_frameRate hf a y).1
    rw [h]
    have r := q.immersion t a
    have j := q.position_slice_smooth a
    exact ((arcDerivative_smooth j r (force_smooth j r)).differentiable (by simp) x).hasDerivAt.neg.deriv
  let r := p.shape.regularPositionAt i.le
  rw [show deriv (fun r => densityB (p.shape.position r) K x) t=_ from v.deriv,
    d,(q.arcTurn_frameRate hf a x).2]
  change _=deriv (current r.position K) x-_
  rw [current_deriv]
  have e := speed_pos r.regular x
  have k := p.zoom
  simp only [densityH,g,q,ForwardImmersion.interior,r,regularPositionAt,scale,force,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] at e ⊢
  field_simp
  ring

end Geometry
end Label
end Material
end Recovery

end

/-! ## Primitive balance on every material subarc -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

variable (p : Flow T K M)

theorem balance (i : 0<t) (x) :
    HasDerivAt (fun s => prim (dataAt p s).density.b x)
      ((dataAt p t).F x-(dataAt p t).F 0-prim (dataAt p t).density.h x) t := by
  let q := p.shape.interior
  have a : t∈Ioi (0:ℝ) := i
  have s : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => densityB (q.position z.1) K z.2) (Ioi 0 ×ˢ univ) :=
    (q.speed_joint_smooth.div_const K).mul
      ((((q.curvature_joint_smooth.div_const K).pow 2).div_const _).add contDiffOn_const)
  have h := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=x)
    (F:=fun t => densityB (p.shape.position t) K) q.time_open (s.of_le (by simp)) a
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f:=fun r => ∫ y in 0..x,densityB (p.shape.position r) K y) ?_
  · apply h.congr_deriv
    have w := (dataAt p t).density.ch
    rw [dataAt,current_eq]
    change _=current (p.shape.position (max 0 t)) K x-current (p.shape.position (max 0 t)) K 0-
      prim (densityH (p.shape.position (max 0 t)) K) x
    change Continuous (densityH (p.shape.position (max 0 t)) K) at w
    rw [max_eq_right i.le] at w ⊢
    let r := p.shape.regularPositionAt i.le
    have z : ContDiff ℝ ∞ (current (p.shape.position t) K) := current_smooth r K
    have l := z.continuous_deriv (by simp)
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (z.differentiable (by simp) y).hasDerivAt) (l.intervalIntegrable _ _),
      prim,←intervalIntegral.integral_sub (l.intervalIntegrable _ _) (w.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun y _ => balance_point p i y)
  · filter_upwards [Ioi_mem_nhds i] with r u
    change prim (densityB (p.shape.position (max 0 r)) K) x=_
    rw [max_eq_right (le_of_lt u)]
    rfl

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.current_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.current_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.balance_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.balance
