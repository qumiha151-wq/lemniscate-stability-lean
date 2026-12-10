import Migration.SupportTanIdentity
import Migration.SupportSquareIdentity
import Migration.SupportHeightIdentity
import Migration.SupportTests
import Migration.ReferenceSupportComparison

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Packed.Support

/-- Every point of the actual reflected, translated and exactly closed
500-mode initial immersion lies above the horizontal line of height 1/1000. -/
theorem certified_initial_height (u:ℝ) : 1/1000≤(curve u).im :=
  support_of_tests tangent height differentiable_tangent differentiable_height start_bound
    (fun x _=>tangent_rate TanIdentity.identity x) height_mean
    (fun x _=>height_rate HeightIdentity.identity x) (fun x _=>height_cap SquareIdentity.identity x) u

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.certified_initial_height
