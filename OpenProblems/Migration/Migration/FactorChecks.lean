import Migration.FactorIdentities
import Migration.FactorData
import Migration.FactorTail
import Migration.FactorStart

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate ExactInitial.Packed
namespace Fejer


set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem angle_ok : reality sampleG = true := by decide +kernel
theorem field_ok : tangentTest sampleG sampleW sampleR = true := by decide +kernel
theorem square_ok : squareTest sampleZ sampleA = true := by decide +kernel
theorem slope_ok : slopeTest sampleA sampleW sampleV = true := by decide +kernel

theorem widths : maxShift sampleG ≤ 128 ∧ maxShift sampleW ≤ 128 ∧ maxShift sampleZ ≤ 128 := by
  decide +kernel

theorem start_values : origin sampleG = (935370725598350,0) ∧
    origin sampleW = (759197520266160,831426320140589) := by decide +kernel

theorem error_sums : sampleR.mass * 10^7 ≤ 2^100 ∧ sampleV.mass * 10^7 ≤ 2^101 ∧
    sampleTail.mass * 10^7 ≤ 2^176 := by decide +kernel

theorem dc_bound : dc (-64) sampleA * 1000000 ≤ (88591:ℤ) * 2^100 := by decide +kernel

end Fejer

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.angle_ok
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.field_ok
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.square_ok
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.slope_ok
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.widths
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.start_values
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.error_sums
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.dc_bound
