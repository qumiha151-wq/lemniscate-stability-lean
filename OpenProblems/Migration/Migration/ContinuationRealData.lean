import Migration.ContinuationPath

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes

def realData (f : ℝ → ℝ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f) : Data :=
  phaseData (fun s => (f s:ℂ)) (fun s => congrArg Complex.ofReal (per s))
    ((Complex.ofRealCLM.contDiff.comp sm).of_le (by decide))

theorem realData_apply (f : ℝ → ℝ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f)
    (n : ℤ) : realData f per sm n = (1+(n:ℝ)^2) • coeff (fun s => (f s:ℂ)) n := rfl

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.realData_apply
