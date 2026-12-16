import PenalizedMigration.BasinIntrinsic

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow RestartTube MaterialGauge

variable {γ : ℝ → ℂ} {f : ℝ → ℝ} {r : ℝ}

theorem Chart.speed_eq (c : Chart γ r f) (x : ℝ) : speed γ x = r := by
  rw [speed,(c.2.2.2.2 x).deriv,norm_mul,ProjectedAngle.unit_direction,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos c.1]

theorem Chart.scale_eq (c : Chart γ r f) : scaleOf γ = r := by
  have v : speed γ = fun _ => r := funext (fun x => c.speed_eq x)
  rw [scaleOf,distanceAlong,v,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_div_cancel_left₀ _ period_pos.ne']

theorem Chart.loop (c : Chart γ r f) : Loop γ := by
  obtain ⟨pos,per,pg,sm,v⟩ := c
  have eq : deriv γ = fun x => (r:ℂ)*direction (f x) := funext fun x => (v x).deriv
  have speed_eq (x : ℝ) : speed γ x = r := Chart.speed_eq ⟨pos,per,pg,sm,v⟩ x
  refine ⟨per,?_,?_,?_⟩
  · apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (v x).differentiableAt,?_⟩
    rw [eq]
    unfold direction
    have hc : ContDiff ℝ ∞ (fun x => (f x:ℂ)) := Complex.ofRealCLM.contDiff.comp sm
    exact contDiff_const.mul (hc.mul contDiff_const).cexp
  · intro x
    rw [eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (direction_ne _)
  · have d (x : ℝ) : HasDerivAt f (iteratedDeriv 1 f x) x := by
      simpa only [iteratedDeriv_zero] using diff_jet sm 0 x
    have B : AngularSlice γ (fun y => direction (f y)) (iteratedDeriv 1 f) (iteratedDeriv 2 f) r :=
      ⟨pos,fun y => (v y).deriv,fun y => ProjectedAngle.unit_direction _,
        fun y => direction_rate (d y),diff_jet sm 1⟩
    have k (x : ℝ) : speed γ x * curvature γ x = iteratedDeriv 1 f x := by
      rw [speed_eq,(B.components x).1,mul_div_cancel₀ _ pos.ne']
    simp_rw [k]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((sm.continuous_iteratedDeriv 1 (by decide)).intervalIntegrable ..),sub_eq_zero]
    simpa only [zero_add] using pg 0

theorem Chart.flat_label (c : Chart γ r f) : label γ = id := by
  rw [c.loop.label_eq]
  funext x
  exact uniformLabel_eq_id c.loop.still period_pos (mem_univ (0:ℝ)) rfl
    (fun z => (c.speed_eq z).trans (c.speed_eq 0).symm) x

/-- The centre belongs to every ball in the assertion, independently of
the reference crossing computation. -/
theorem Chart.close {δ : ℝ} (c : Chart γ r f) (pos : 0 < δ) : Close γ r δ γ := by
  have e : profile γ = curvatureJet γ r := by
    rw [c.loop.profile_eq,c.flat_label,Function.comp_id,c.scale_eq]
  refine ⟨c.loop,by simpa using pos,by simpa [c.scale_eq] using pos,
    by simpa using pos,?_⟩
  rw [e,sub_self]
  simpa [energy] using sq_pos_of_pos pos

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Chart.loop
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Chart.flat_label
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Chart.close
