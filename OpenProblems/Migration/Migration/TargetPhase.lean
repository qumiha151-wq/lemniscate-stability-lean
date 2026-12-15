import Migration.TargetTables

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def wave (x : ℝ) := series data x / 2^20
def model := trialPrimitive 144 52 tan
def factor := trialPrimitive 20 52 fac

theorem wave_smooth : ContDiff ℝ ∞ wave := (series_smooth data).div_const _

theorem wave_origin : wave 0 = ((-91/128:ℚ):ℝ) := by
  have s (ms : List Mode) : series ms 0 = (((ms.map fun m=>m.2.1).sum:ℤ):ℝ) := by
    simp [series,List.map_map,Function.comp_def]
  have n : (data.map fun m=>m.2.1).sum = -745472 := by decide +kernel
  rw [wave,s,n]
  norm_num

theorem wave_symbol (x : ℝ) :
    evalAt (-500) (baseSymbol data) x = (2:ℂ)^89 * Complex.I * ((deriv wave x:ℝ):ℂ) := by
  have b : ∀ m ∈ data, m.1 ≤ 500 := by decide +kernel
  have h : deriv wave x = seriesSlope data x / 2^20 := ((series_deriv data x).div_const _).deriv
  rw [evalAt,symbol_base_value data b,h]
  push_cast
  ring

theorem model_diff : Differentiable ℝ model := fun x => (trial_deriv 144 52 tan x).differentiableAt
theorem factor_diff : Differentiable ℝ factor := fun x => (trial_deriv 20 52 fac x).differentiableAt

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.wave_smooth
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.wave_origin
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.wave_symbol
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.model_diff
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.factor_diff
