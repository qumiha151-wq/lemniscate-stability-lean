import SolitonClassification.Minimum.Winding
import LengthGrowth.ActualFlow.NashSharp

/-! # Matching the arclength curve in the two independent projects -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (p : ClosedFrenetCurve)

/-- The same arclength parametrization in Cartesian coordinates. -/
def asPlane : ClosedUnitFrenetCurve where
  period := p.period
  period_pos := p.period_pos
  x s := (p.curve s).re
  y s := (p.curve s).im
  tx s := (p.tangent s).re
  ty s := (p.tangent s).im
  k := p.curvature
  v := p.curvature₁
  w := p.curvature₂
  dx s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.curve_deriv s)
  dy s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.curve_deriv s)
  dtx s := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.tangent_deriv s)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dty s := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.tangent_deriv s)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dk := p.curvature_deriv
  dv := p.curvature₁_deriv
  continuous_w := p.curvature₂_continuous
  unit s := by
    rw [sq,sq,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,p.tangent_unit,one_pow]
  periodic_x := p.curve_periodic.comp Complex.re
  periodic_y := p.curve_periodic.comp Complex.im
  periodic_tx := p.tangent_periodic.comp Complex.re
  periodic_ty := p.tangent_periodic.comp Complex.im
  periodic_k := p.curvature_periodic
  periodic_v := p.curvature₁_periodic

theorem curvature_match :
    (asPlane p).positionCurvature = p.curvature := (asPlane p).positionCurvature_eq

theorem force_match : (asPlane p).positionForce=p.force := (asPlane p).positionForce_eq

theorem bending_match : bending (asPlane p)=2*p.energy := by
  rw [bending,curvature_match,ClosedFrenetCurve.energy]
  change (∫ s in (0:ℝ)..p.period,p.curvature s^2)=_
  ring

theorem square_match : square (asPlane p)=p.dissipation := by
  rw [square,force_match];rfl

theorem work_match :
    work (asPlane p)=(∫ s in (0:ℝ)..p.period,p.curvature s*p.force s) := by
  rw [work,curvature_match,force_match];rfl

theorem product_match :
    (asPlane p).period*bending (asPlane p)=2*p.energy*p.period := by
  rw [bending_match];exact mul_comm _ _

theorem unit_turn {n : ℝ} (hn : n=1 ∨ n= -1) :
    (2*π*n)^2=tau^2 ∧ (2*π*n)^4=tau^4 ∧ 1≤n^2 := by
  rcases hn with rfl|rfl <;> norm_num [tau]
  ring

theorem turn_level {n : ℝ} (hn : n=1 ∨ n= -1)
    (turn : (∫ s in (0:ℝ)..p.period,p.curvature s)=2*π*n) :
    ∃ m : ℤ,(m=1 ∨ m= -1) ∧
      (∫ s in (0:ℝ)..(asPlane p).period,(asPlane p).positionCurvature s)=m*tau := by
  rw [curvature_match]
  change ∃ m : ℤ, _ ∧ (∫ s in (0:ℝ)..p.period,p.curvature s)=m*tau
  rw [turn]
  rcases hn with rfl|rfl
  · exact ⟨1,Or.inl rfl,by norm_num [tau]⟩
  exact ⟨-1,Or.inr rfl,by norm_num [tau]⟩

end OneTurnFlow

#print axioms OneTurnFlow.curvature_match
#print axioms OneTurnFlow.force_match
#print axioms OneTurnFlow.bending_match
#print axioms OneTurnFlow.product_match
#print axioms OneTurnFlow.turn_level
