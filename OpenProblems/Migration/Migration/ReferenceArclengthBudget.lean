import Migration.ReferenceArclengthError

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided

/-- Numerical consequences of the residual-energy bound for the actual
    starting radius and the change of spatial labels. -/
theorem arclength_budget_of_mean
    (small:‖discarded‖≤1296/(10:ℝ)^36)
    {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b) (per:D.period=PhysicalModes.period)
    (launch:D.position a=curve) (x:ℝ) :
    |speed curve x-8|≤10368/(10:ℝ)^36 ∧ |launchRadius-8|≤10368/(10:ℝ)^36 ∧
    |deriv (uniformLabel (folded D ab.le) PhysicalModes.period 0) x-1|≤2593/(10:ℝ)^36 ∧
    |uniformLabel (folded D ab.le) PhysicalModes.period 0 x-x|≤(2593/(10:ℝ)^36)*|x| := by
  have s:8*‖discarded‖≤10368/(10:ℝ)^36:=by linarith only [small]
  have l:2*‖discarded‖/(1-‖discarded‖)≤2593/(10:ℝ)^36:=by
    apply (div_le_iff₀ (sub_pos.mpr discarded_lt_one)).mpr
    linarith only [small]
  exact ⟨(speed_correction x).trans s,radius_correction.trans s,
    (label_deriv_error D ab per launch x).trans l,
    (label_displacement D ab per launch x).trans (mul_le_mul_of_nonneg_right l (abs_nonneg x))⟩

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.arclength_budget_of_mean
