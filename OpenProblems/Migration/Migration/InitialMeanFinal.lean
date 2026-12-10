import Migration.InitialMeanIdentity
import Migration.InitialMeanConditional

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Packed Packed.Certificate

/-- Absolute closure correction for the reference angle with all 500 modes
and both dyadic adjustments. -/
theorem discarded_le_1296e36 : ‖discarded‖≤1296/(10:ℝ)^36 := by
  exact discarded_from_polynomial_identities identity_real identity_imag

theorem discarded_lt_3076e36 : ‖discarded‖<3076/(10:ℝ)^36 :=
  discarded_le_1296e36.trans_lt (by norm_num)

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_le_1296e36
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_lt_3076e36
