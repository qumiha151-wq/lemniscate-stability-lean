import Migration.GeometricJetWindow
import Migration.ReferencePhaseCurvature

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes OneSided ProjectedAngle

/-- Every smooth realization from the fixed reference starts inside a strict
uniform tube in spatial derivatives zero, one and two for a positive time. -/
theorem realization_initial_window {a b : ℝ} (D : ClosedMaterial a b) (ab : a < b)
    (per : D.period = PhysicalModes.period) (start : D.position a = curve)
    (R : Realization D ab (fun z => corrected (-discarded) (initialAngle z + Real.pi))) :
    ∃ h ∈ Ioc 0 R.duration, ∀ t ∈ Icc 0 h, ∀ x ∈ Icc 0 PhysicalModes.period,
      |R.phaseAt t x-(initialAngle x+Real.pi)| < 4/(10:ℝ)^29 ∧
      |deriv (R.phaseAt t) x-rawSlope x| < 2/(10:ℝ)^26 ∧
      |deriv (deriv (R.phaseAt t)) x-rawSecond x| < 2/(10:ℝ)^23 := by
  have A : Continuous initialAngle := (raw_smooth referenceModes).continuous
  have V : Continuous rawSlope := continuous_iff_continuousAt.mpr (fun x => (slope_deriv x).continuousAt)
  have W : Continuous rawSecond := continuous_iff_continuousAt.mpr (fun x => (second_deriv x).continuousAt)
  apply R.positive_jet_window (fun z => initialAngle z.1 + Real.pi) (fun z => rawSlope z.1)
    (fun z => rawSecond z.1) ((A.comp continuous_fst).add continuous_const)
    (V.comp continuous_fst) (W.comp continuous_fst)
  intro x hx
  rw [realization_phase_zero D ab R]
  obtain ⟨p,d⟩ := launch_phase_bounds D ab per start hx
  have dd := launch_phase_second_error D ab per start hx
  rw [show deriv initialAngle=rawSlope from funext (fun z => (angle_deriv z).deriv)] at d dd
  rw [(slope_deriv x).deriv] at dd
  exact ⟨p.trans_lt (by norm_num),d.trans_lt (by norm_num),dd.trans_lt (by norm_num)⟩

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.realization_initial_window
