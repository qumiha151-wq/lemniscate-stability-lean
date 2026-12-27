import LengthGrowth.LongChords.FrameConstants

/-! # Regular closed curves in scaled Cartesian coordinates -/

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

def sample : Sample r₀.period (scale K) where
  ρ := fun x => speed r₀.position x/K
  u := fun x => curvature r₀.position x/K
  p := fun x => curvatureGradient r₀.position x/K^2
  f := fun x => force r₀.position x/K
  period := r₀.period_pos
  high := by unfold scale;positivity
  cr := (speed_smooth r₀.smooth r₀.regular).continuous.div_const _
  speed := fun x => div_pos (speed_pos r₀.regular x) k₀
  du := by
    intro x
    apply ((curvature_hasDerivAt r₀.smooth r₀.regular x).div_const K).congr_deriv
    simp only [scale]
    field_simp
  dp := by
    intro x
    apply ((curvatureGradient_hasDerivAt r₀.smooth r₀.regular x).div_const (K^2)).congr_deriv
    simp only [scale,bend,force]
    field_simp
    ring
  df := ((force_smooth r₀.smooth r₀.regular).differentiable (by simp)).div_const _
  cf := ((force_smooth r₀.smooth r₀.regular).div_const K).continuous_deriv (by simp)
  pr := fun x => by simp only [speed_periodic r₀.smooth r₀.periodic x]
  pu := fun x => by simp only [curvature_periodic r₀.smooth r₀.regular r₀.periodic x]
  pp := fun x => by simp only [curvatureGradient_periodic r₀.smooth r₀.regular r₀.periodic x]
  pf := fun x => by simp only [force_periodic r₀.smooth r₀.regular r₀.periodic x]
  pdf := actual_deriv_periodic (fun x => by simp only [force_periodic r₀.smooth r₀.regular r₀.periodic x])
    (((force_smooth r₀.smooth r₀.regular).differentiable (by simp)).div_const _)

end Geometry
end Label
end Material
end Recovery

end

/-! ## Geometric Frenet frame in a Cartesian coordinate -/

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

def component (o : ℂ) (L : ℂ →L[ℝ] ℝ) (bL : ∀ z, |L z|≤‖z‖) :
    (sample r₀ k₀).Component where
  X := fun x => (L (r₀.position x)-L o)/K
  T := fun x => L (tangent r₀.position x)
  N := fun x => L (normal r₀.position x)
  dx := by
    intro x
    have j := hasDerivAt_speed_smul_arcDerivative r₀.regular
      (r₀.smooth.differentiable (by simp)) x
    apply (((L.hasFDerivAt.comp_hasDerivAt x j).sub_const (L o)).div_const K).congr_deriv
    simp only [sample,tangent,map_smul,smul_eq_mul]
    ring
  dt := by
    intro x
    apply (L.hasFDerivAt.comp_hasDerivAt x
      (tangent_hasDerivAt r₀.smooth r₀.regular x)).congr_deriv
    rw [←Complex.real_smul,map_smul,smul_eq_mul]
    simp only [sample,scale]
    field_simp
  dn := by
    intro x
    apply (L.hasFDerivAt.comp_hasDerivAt x
      (normal_hasDerivAt r₀.smooth r₀.regular x)).congr_deriv
    rw [neg_mul,map_neg,←Complex.real_smul,map_smul,smul_eq_mul]
    simp only [sample,scale]
    field_simp
  bx := fun x => by simp only [r₀.periodic x]
  bt := fun x => by simp only [tangent_periodic r₀.smooth r₀.periodic x]
  bn := fun x => by simp only [normal_periodic r₀.smooth r₀.periodic x]
  normT := fun x => (bL _).trans_eq (tangent_unit r₀.regular x)
  normN := fun x => (bL _).trans_eq (normal_unit r₀.regular x)

end Geometry
end Label
end Material
end Recovery

end

/-! ## Physical bending, length and dissipation -/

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

theorem mass : (sample r₀ k₀).density.mass=
    materialEnergy r₀.position r₀.period/K^3+scale K^2*(r₀.length/K) := by
  let γ := r₀.position
  have k := (curvature_smooth r₀.smooth r₀.regular).continuous
  have s := (speed_smooth r₀.smooth r₀.regular).continuous
  have i : Continuous (fun x => 1/2*(curvature γ x^2*speed γ x)/K^3) :=
    (continuous_const.mul ((k.pow 2).mul s)).div_const _
  have j : Continuous (fun x => scale K^2*(speed γ x/K)) := continuous_const.mul (s.div_const _)
  unfold materialEnergy PeriodicRegularPosition.length materialLength Density.mass prim
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_div,
    ←intervalIntegral.integral_div,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Sample.density,Sample.mu,sample,bend,γ]
  ring

theorem length : (sample r₀ k₀).len=r₀.length/K :=
  intervalIntegral.integral_div _ _

theorem diss : (sample r₀ k₀).diss=materialDissipation r₀.position r₀.period/K^3 := by
  unfold materialDissipation
  rw [←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [sample]
  ring

end Geometry
end Label
end Material
end Recovery

end

/-! ## Stress inversion in the actual Cartesian frame -/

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

theorem radius (x : ℝ) :
    Phase.Time.radius (bend (sample r₀ k₀).u x) ((sample r₀ k₀).p x)=
      ‖stress r₀.position x‖/K^2 := by
  simp only [Phase.Time.radius,sample,bend]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow (‖stress r₀.position x‖),stress_identity r₀.regular]
  ring

theorem projected (o : ℂ) (L : ℂ →L[ℝ] ℝ) (bL : ∀ z, |L z|≤‖z‖)
    (h₀ : (sample r₀ k₀).Bounds c A) (ξ y) :
    ((component r₀ k₀ o L bL).axis h₀ ξ).raw y=
      (sample r₀ k₀).density.pull ξ (fun x => L (stress r₀.position x)/K^2) y := by
  rw [Sample.Component.stress]
  unfold Density.pull
  generalize (sample r₀ k₀).density.param ξ y=x
  simp only [component,sample,bend,stress]
  rw [show (curvature r₀.position x:ℂ)^2/2=↑(curvature r₀.position x^2/2:ℝ)
    by push_cast;rfl,←Complex.real_smul,←Complex.real_smul,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem aligned (o : ℂ) (h₀ : (sample r₀ k₀).Bounds c A) (ξ) :
    ((component r₀ k₀ o Complex.reCLM Complex.abs_re_le_norm).axis h₀ ξ).Aligned
      ((component r₀ k₀ o Complex.imCLM Complex.abs_im_le_norm).axis h₀ ξ) := by
  apply Sample.Component.aligned
  · intro x
    simp [component,normal]
  · intro x
    simp [component,normal]
  · intro x
    have r := congrArg (· ^ 2) (tangent_unit r₀.regular x)
    rw [Complex.sq_norm,Complex.normSq_apply] at r
    simp [component,normal,pow_two] at r ⊢
    exact r

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.sample
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.component
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.mass
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.length
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.diss
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.radius
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.projected
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.aligned
