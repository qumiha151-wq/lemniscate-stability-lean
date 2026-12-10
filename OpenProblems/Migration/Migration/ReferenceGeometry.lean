import Migration.ReferenceImmersion

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes ProjectedAngle GeometricRate

theorem curve_smooth : ContDiff ℝ ∞ curve := by
  have sm : ContDiff ℝ ∞ initialAngle := raw_smooth referenceModes
  have d:=reflected_deriv (sm.differentiable (by simp)) discarded center
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x=>(d x).differentiableAt,?_⟩
  rw [show deriv curve=(fun x=>(8:ℂ)*(direction (initialAngle x+Real.pi)-(-discarded)))
      from funext (fun x=>(d x).deriv)]
  unfold direction
  have cast : ContDiff ℝ ∞ (fun x=>((initialAngle x+Real.pi:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (sm.add contDiff_const)
  fun_prop

private def held : SmoothPeriodicImmersion (univ:Set ℝ) where
  time_open:=isOpen_univ
  period:=PhysicalModes.period
  period_pos:=PhysicalModes.period_pos
  position:=fun _=>curve
  joint_smooth:=curve_smooth.comp_contDiffOn contDiffOn_snd
  periodic:=fun _ _=>periodic
  immersion:=fun _ _=>regular

/-- Vanishing of the signed total curvature of the actual 500-mode
closed initial immersion, including reflection and closure correction. -/
theorem total_turn_zero :
    (∫s in 0..PhysicalModes.period,speed curve s*curvature curve s)=0 := by
  let ψ:=fun x=>initialAngle x+Real.pi
  have diff : Differentiable ℝ initialAngle := (raw_smooth referenceModes).differentiable (by simp)
  have dψ : Differentiable ℝ ψ := diff.add_const Real.pi
  have per : Function.Periodic ψ PhysicalModes.period := fun x=>congrArg (·+Real.pi) (raw_periodic referenceModes x)
  have small : ‖-discarded‖<1 := by simpa using discarded_lt_one
  have lifts (x:ℝ) : tangent curve x=direction (corrected (-discarded) (ψ x)) :=
    tangent_corrected (γ:=curve) (φ:=ψ) (ρ:=8) (by norm_num) small
      (fun y=>(reflected_deriv diff discarded center y).deriv) x
  exact MaterialAngle.zero_of_initial_periodic held (a:=0) (mem_univ _)
    ((differentiable_corrected small).comp dψ) lifts (fun x=>congrArg (corrected (-discarded)) (per x))

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.curve_smooth
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.total_turn_zero
