import MigrationVerified
import PenalizedMigration.ChargeProof

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge
set_option maxHeartbeats 600000

/-- The physical-time free motion, with the initial labels fixed and
zero tangential velocity on the entire closed interval. -/
theorem free_normal_migration :
    ∃ a : ℝ, Seed.Root a ∧ Migrates (Seed.curve27 a) 0 :=
  Charge.free_normal path_000_453 boundary

#print axioms free_normal_migration
end MigrationWitness
