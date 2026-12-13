import Migration.ScalarCentral
import Migration.ScalarPolynomial
import Migration.ScalarTotals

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

open Flow GeometricRate ProjectedAngle


open ExactInitial.Packed
namespace Moments

set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def check (g : Table) := valid g && decide (budget (sample g))

theorem first_model : check model0 = true := by decide +kernel

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.first_model
