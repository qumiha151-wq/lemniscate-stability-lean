import LengthGrowth.LongChords.CubicMotion

/-! # Time integration up to the initial trace -/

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

structure Joint {P ε : ℝ} (Z : ℝ → Row P ε) : Prop where
  cr : Continuous (fun z : ℝ×ℝ => (Z z.1).sample.ρ z.2)
  cu : Continuous (fun z : ℝ×ℝ => (Z z.1).sample.u z.2)
  cp : Continuous (fun z : ℝ×ℝ => (Z z.1).sample.p z.2)
  cf : Continuous (fun z : ℝ×ℝ => (Z z.1).sample.f z.2)
  cg : Continuous (fun z : ℝ×ℝ => (Z z.1).gradF z.2)
  cn : Continuous (fun z : ℝ×ℝ => (Z z.1).next z.2)
  ca : Continuous (fun z : ℝ×ℝ => (Z z.1).angle z.2)
  cy : Continuous (fun z : ℝ×ℝ => (Z z.1).labelY z.2)
  ci : Continuous (fun z : ℝ×ℝ => (Z z.1).invM)
  cq : Continuous (fun z : ℝ×ℝ => (Z z.1).sample.density.drift z.2)

theorem joint : Joint (row a₁ l₀) where
  cr := a₁.continuous (fun γ x => speed γ x/K)
    (fun d => d.speed_joint_smooth.continuousOn.div_const _)
  cu := a₁.continuous (fun γ x => curvature γ x/K)
    (fun d => d.curvature_joint_smooth.continuousOn.div_const _)
  cp := a₁.continuous (fun γ x => curvatureGradient γ x/K^2)
    (fun d => d.curvatureGradient_joint_smooth.continuousOn.div_const _)
  cf := a₁.continuous (fun γ x => force γ x/K)
    (fun d => d.force_joint_smooth.continuousOn.div_const _)
  cg := by
    apply a₁.continuous (fun γ => forceRate γ K)
    intro I d
    exact continuousOn_const.mul
      (d.arcDerivative_joint_smooth (f:=fun t => force (d.position t)) d.force_joint_smooth).continuousOn
  cn := by
    apply a₁.continuous (fun γ => forceSecond γ K)
    intro I d
    have u := d.arcDerivative_joint_smooth (f:=fun t => force (d.position t)) d.force_joint_smooth
    have v := joint_smooth_deriv_space (f:=fun t => speedJet (d.position t)) d.time_open u
    exact (continuousOn_const.div (d.speed_joint_smooth.continuousOn.div_const _)
      (fun z i => (div_pos (speed_pos (d.immersion z.1 i.1) z.2) p₀.zoom).ne')).mul v.continuousOn
  ca := by
    apply a₁.continuous (fun γ x => (l₀.L (tangent γ x),l₀.L (normal γ x)))
    intro I d
    exact (l₀.L.continuous.comp_continuousOn d.tangent_joint_smooth.continuousOn).prodMk
      (l₀.L.continuous.comp_continuousOn d.normal_joint_smooth.continuousOn)
  cy := by
    have v : Continuous (path a₁).offset := continuous_iff_continuousAt.mpr fun t =>
      (prime (path a₁).cmotion t).continuousAt
    exact (path a₁).cc.add (v.comp continuous_fst)
  ci := ((path a₁).cm.inv₀ (fun t => ((path a₁).atTime t).mp.ne')).comp continuous_fst
  cq := by
    let d := path a₁
    exact (d.cd.sub (d.center_ct.comp continuous_fst)).div (d.cm.comp continuous_fst)
      (fun z => (d.atTime z.1).mp.ne')

end Cubic
end Label
end Material
end Recovery

end

/-! ## The rectangle identity including the initial endpoint -/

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

theorem Joint.integrands {Z : ℝ → Row P ε} (i : Joint Z) :
    Continuous (Function.uncurry fun t => (Z t).density k₀ w) ∧
    Continuous (Function.uncurry fun t => (Z t).timeTerm k₀ w) ∧
    Continuous (Function.uncurry fun t => (Z t).mainTerm k₀ w) ∧
    Continuous (Function.uncurry fun t => (Z t).remainder k₀ w) := by
  have hv := w.cv.comp i.cy
  have hd := w.cd.comp i.cy
  have hdd := w.continuous.comp i.cy
  have h := k₀.ch.comp i.ca
  have j := k₀.cd.comp i.ca
  have m := k₀.cdd.comp i.ca
  obtain ⟨a,b,c,f,r,d,_,_,u,q⟩ := i
  simp only [Function.comp_def] at hv hd hdd h j m
  unfold Function.uncurry Row.density Row.timeTerm time Row.mainTerm main A₀
    Row.remainder error Rq R₁ R₂ C₀
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem rectangle {F G : ℝ → ℝ → ℝ} (j : Continuous (Function.uncurry F))
    (l : Continuous (Function.uncurry G))
    (d : ∀ t,0<t → ∀ x,HasDerivAt (fun r => F r x) (G t x) t)
    (m : 0≤P) (i : 0≤s) (b : s≤t) :
    (∫ r in s..t,prim (G r) P)=prim (F t) P-prim (F s) P := by
  have k : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc 0 P))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      l.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e (x) : (∫ r in s..t,G r x)=F t x-F s x := by
    have a : Continuous (fun r => F r x) := j.comp (continuous_id'.prodMk continuous_const)
    have c : Continuous (fun r => G r x) := l.comp (continuous_id'.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le b a.continuousOn
      (fun r y => d r (i.trans_lt y.1) x) (c.intervalIntegrable _ _)
  have a (r) : Continuous (F r) := j.comp (continuous_const.prodMk continuous_id')
  unfold prim
  rw [←intervalIntegral.integral_sub ((a t).intervalIntegrable _ _) ((a s).intervalIntegrable _ _)]
  simp only [←e,intervalIntegral.integral_of_le b,intervalIntegral.integral_of_le m]
  exact integral_integral_swap k

end Cubic
end Label
end Material
end Recovery

end

/-! ## A time primitive for the cubic forcing term -/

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

def integral (t : ℝ) := prim ((row a₁ l₀ t).mainTerm k₀ w) p₀.shape.period
def cubic (t : ℝ) := prim ((row a₁ l₀ t).density k₀ w) p₀.shape.period
def correction (t : ℝ) := prim ((row a₁ l₀ t).remainder k₀ w) p₀.shape.period

theorem rates :
    Continuous (integral a₁ l₀ k₀ w) ∧ Continuous (correction a₁ l₀ k₀ w) := by
  obtain ⟨_,_,a,b⟩ := (joint a₁ l₀).integrands k₀ w
  exact ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' a 0 _,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' b 0 _⟩

theorem primitive (i : 0≤t) :
    prim (integral a₁ l₀ k₀ w) t =
    cubic a₁ l₀ k₀ w t-cubic a₁ l₀ k₀ w 0-scale K*prim (correction a₁ l₀ k₀ w) t := by
  obtain ⟨a,b,_⟩ := (joint a₁ l₀).integrands k₀ w
  obtain ⟨h,r⟩ := rates a₁ l₀ k₀ w
  have e := rectangle a b (fun _ i => density_rate a₁ l₀ k₀ w i) p₀.shape.period_pos.le le_rfl i
  have g : Continuous (fun s => scale K*correction a₁ l₀ k₀ w s) := continuous_const.mul r
  rw [eq_sub_iff_add_eq]
  change (∫ s in 0..t,integral a₁ l₀ k₀ w s)+scale K*(∫ s in 0..t,correction a₁ l₀ k₀ w s)=_
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (h.intervalIntegrable _ _) (g.intervalIntegrable _ _)]
  apply Eq.trans _ e
  exact intervalIntegral.integral_congr fun r _ => ((row a₁ l₀ r).integrated k₀ w).symm

end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Joint.integrands
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.rectangle
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.rates
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.primitive
