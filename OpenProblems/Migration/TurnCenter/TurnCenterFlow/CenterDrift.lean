import TurnCenterFlow.CenterVariation

/-! # Transport of first variations and the actual displacement estimate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

structure Run where
  c : ForwardImmersion
  hf : c.IsNormalFEF
  n : ℝ
  nz : n ≠ 0
  turn : arcTurn (c.position 0) 0 c.period=2*π*n

namespace Run
variable (r : Run)
def cut (h : 0≤t) : Slice where
  c := (r.c.regularPositionAt h).closedFrenetCurve
  n := r.n
  nz := r.nz
  turns := (r.c.nash_closed_turn_at r.hf h).trans r.turn

theorem energy (h : 0≤t) : (r.cut h).c.energy = r.c.energy t :=
  (r.c.regularPositionAt h).closedFrenetCurve_energy
theorem diss (h : 0≤t) : (r.cut h).c.dissipation = r.c.dissipation t :=
  (r.c.regularPositionAt h).closedFrenetCurve_dissipation
theorem rad (h : 0≤t) : (r.cut h).radius=radius r.c r.n t := by
  rw [Slice.radius,r.energy];rfl

theorem ctr (h : 0≤t) (e : ℂ) :
    (r.cut h).center e = inner ℝ e (center r.c r.n t) := by
  rw [center_proj h, Slice.center]
  let p := r.c.regularPositionAt h
  have j := p.integral_comp_inverse (f:=fun s => ActualFlow.curvature p.position s*
    inner ℝ e (p.position s))
    ((ActualFlow.curvature_smooth p.smooth p.regular).continuous.mul
      (continuous_const.inner p.smooth.continuous))
  refine congrArg (· / (2*π*r.n)) ?_
  refine Eq.trans ?_ (j.trans ?_)
  · apply intervalIntegral.integral_congr
    intro s _
    change p.closedFrenetCurve.curvature s*_ = _
    rw [p.closedFrenetCurve_curvature]
    rfl
  · apply intervalIntegral.integral_congr
    intro s _
    change ActualFlow.curvature p.position s*inner ℝ e (p.position s)*
      ActualFlow.speed p.position s = inner ℝ e (p.position s)*
        (ActualFlow.curvature p.position s*ActualFlow.speed p.position s)
    ring

theorem projected (h : 0≤t) (e : ℂ) :
    (r.cut h).flux e = ∫ u in 0..r.c.period, loss (innerSL ℝ e) (r.c.position t) u := by
  let p := r.c.regularPositionAt h
  have j := p.integral_comp_inverse (f:=fun s => ActualFlow.curvature p.position s*
    ActualFlow.force p.position s*inner ℝ e (ActualFlow.normal p.position s))
    (((ActualFlow.curvature_smooth p.smooth p.regular).continuous.mul
      (ActualFlow.force_smooth p.smooth p.regular).continuous).mul
      (continuous_const.inner (ActualFlow.normal_smooth p.smooth p.regular).continuous))
  refine Eq.trans ?_ j
  apply intervalIntegral.integral_congr
  intro s _
  have d : p.closedFrenetCurve.tangent s=
      ActualFlow.tangent p.position (p.arclengthInverse s) :=
    (ActualFlow.inverse_comp_position_hasDerivAt p.smooth p.inverse_hasDerivAt s).deriv
  change p.closedFrenetCurve.curvature s*p.closedFrenetCurve.force s*
    inner ℝ e (I*p.closedFrenetCurve.tangent s) = _
  rw [p.closedFrenetCurve_curvature,p.closedFrenetCurve_force,d]
  rfl

theorem support (h : 0≤t) (i : (r.cut h).Support b) :
    ∀ e : ℂ, ‖e‖=1 → ∃ y ∈ range (r.c.position t),
      inner ℝ e (center r.c r.n t)+b*radius r.c r.n t ≤ inner ℝ e y := by
  intro e he
  obtain ⟨s,hs⟩ := i e he
  rw [r.ctr,r.rad] at hs
  exact ⟨_,⟨(r.c.regularPositionAt h).arclengthInverse s,rfl⟩,hs⟩
end Run

end Motion

end

/-! ## Center displacement over every closed time interval -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

theorem radius_deriv (hf : c.IsNormalFEF) (ht : 0<t) (n : ℝ) :
    HasDerivAt (radius c n)
      ((2*π*|n|)*2*c.dissipation t/(2*c.energy t)^2) t := by
  have h := (c.energy_hasDerivAt_normal hf ht).const_mul 2
  have hp : 2*c.energy t ≠ 0 := mul_ne_zero (by norm_num) (c.energy_pos ht.le).ne'
  apply ((hasDerivAt_const t (2*π*|n|)).div h hp).congr_deriv
  ring

theorem direction (w : ℂ) : ∃ e : ℂ, ‖e‖=1 ∧ inner ℝ e w=‖w‖ := by
  by_cases h : w=0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr h]

theorem Run.drift (r : Run) (bound : ∀ t (h : 0≤t), (r.cut h).SpeedBound b)
    (hs : 0≤s) (st : s≤t) : ‖center r.c r.n t-center r.c r.n s‖ ≤
      b*(radius r.c r.n t-radius r.c r.n s) := by
  obtain ⟨e,he,j⟩ := direction (center r.c r.n t-center r.c r.n s)
  rw [inner_sub_right] at j
  let D (z) := b*radius r.c r.n z - inner ℝ e (center r.c r.n z)
  have mon : MonotoneOn D (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((continuousOn_const.mul (radius_cont r.c r.n)).sub (proj_cont r.c r.n e))
    · rw [interior_Ici]
      intro z hz
      exact (((radius_deriv r.hf hz r.n).const_mul b).sub
        (first_variation (n:=r.n) r.hf hz e)).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro z hz
    have u : 0≤z := le_of_lt hz
    have d := ((radius_deriv r.hf hz r.n).const_mul b).sub
      (first_variation (n:=r.n) r.hf hz e)
    change 0 ≤ deriv D z
    rw [show deriv D z=_ from d.deriv,sub_nonneg]
    have i := (r.cut u).speed_physical (bound z u) he
    rw [r.projected,r.energy,r.diss] at i
    exact (le_abs_self _).trans i
  have q := mon (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans st)) st
  unfold D at q
  linarith only [q,j]

end Motion

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.Run.ctr
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.Run.projected
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.Run.drift
