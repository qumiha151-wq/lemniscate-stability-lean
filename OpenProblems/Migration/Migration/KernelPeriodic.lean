import Migration.KernelControl
import Migration.KernelSummable
import Migration.KernelSeries
import Migration.KernelMoments

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- Scale h is the fourth root of elapsed time. The unit phase factor
i^m from spatial differentiation is omitted as it preserves both norms. -/
def kernel (m : ℕ) (h : ℝ) : ℝ → ℂ :=
  synth (fun n => (symbol m (h*n) : ℂ))

theorem kernel_cont (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Continuous (kernel m h) := synth_cont (symbol_summable_all m hh)

theorem kernel_per (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.Periodic (kernel m h) period := synth_per (symbol_summable_all m hh)

theorem kernel_coeff (m : ℕ) {h : ℝ} (hh : 0 < h) (n : ℤ) :
    coeff (kernel m h) n = (symbol m (h*n) : ℂ) :=
  synth_coeff (symbol_summable_all m hh) n

def Bounds (m : ℕ) (h A B : ℝ) : Prop :=
  meanNorm (kernel m h) ≤ A ∧ h * Laurent.circleEnergy (kernel m h) ≤ B^2

theorem kernel_estimate (m : ℕ) {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/25) :
    let P := ∫ x : ℝ, (symbol m x)^2
    let Q := ∫ x : ℝ, (deriv (symbol m) x)^2
    meanNorm (kernel m h)^2 ≤ 3/5*(P+(P+Q)/50)+5/12*Q ∧
      h * Laurent.circleEnergy (kernel m h) ≤ P+(P+Q)/50 :=
  multiplier (symbol_diff m) (symbol_cont m) (symbol_sq_integrable m)
    (symbol_deriv_sq_integrable m) hh hs (kernel_cont m hh) (kernel_coeff m hh)

variable {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/25)
include hh hs

theorem kernel_zero : Bounds 0 h (7/5) (32/25) := by
  have b := kernel_estimate 0 hh hs
  dsimp only at b
  rw [symbol_sq_zero, symbol_deriv_sq_zero] at b
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [b.1,moment_zero,moment_two]
  · linarith only [b.2,moment_zero,moment_two]

theorem kernel_one : Bounds 1 h (26/25) (33/50) := by
  have b := kernel_estimate 1 hh hs
  dsimp only at b
  rw [symbol_sq_one, symbol_deriv_sq_one] at b
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [b.1,moment_zero,moment_two]
  · linarith only [b.2,moment_zero,moment_two]

theorem kernel_two : Bounds 2 h (41/50) (12/25) := by
  have b := kernel_estimate 2 hh hs
  dsimp only at b
  rw [symbol_sq_two, symbol_deriv_sq_two] at b
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [b.1,moment_zero,moment_two]
  · linarith only [b.2,moment_zero,moment_two]

theorem kernel_three : Bounds 3 h (73/100) (21/50) := by
  have b := kernel_estimate 3 hh hs
  dsimp only at b
  rw [symbol_sq_three, symbol_deriv_sq_three] at b
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [b.1,moment_zero,moment_two]
  · linarith only [b.2,moment_zero,moment_two]


end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_per
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_coeff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_estimate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_two
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_three
