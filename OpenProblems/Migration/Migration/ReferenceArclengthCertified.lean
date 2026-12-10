import Migration.ReferenceArclengthBudget
import Migration.InitialMeanFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided

/-- The uniform arclength coordinate and the speed of the actual 500-mode
    initial immersion are certified with its two exact dyadic corrections. -/
theorem certified_initial_metric {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b)
    (per:D.period=PhysicalModes.period) (launch:D.position a=curve) (x:ℝ) :
    |speed curve x-8|≤10368/(10:ℝ)^36 ∧ |launchRadius-8|≤10368/(10:ℝ)^36 ∧
    |deriv (uniformLabel (folded D ab.le) PhysicalModes.period 0) x-1|≤2593/(10:ℝ)^36 ∧
    |uniformLabel (folded D ab.le) PhysicalModes.period 0 x-x|≤(2593/(10:ℝ)^36)*|x| :=
  arclength_budget_of_mean discarded_le_1296e36 D ab per launch x

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.certified_initial_metric
