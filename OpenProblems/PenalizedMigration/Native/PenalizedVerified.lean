import MigrationVerified
import PenalizedMigration.ChargeProof

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge
set_option maxHeartbeats 600000

/-- The initial shape is fixed independently of the positive penalty. -/
theorem penalized_migration :
    ∃ a : ℝ, Seed.Root a ∧ ∀ lam : ℝ, 0 < lam →
      ∃ c : ℝ, 0<c ∧ Migrates (fun x => (c:ℂ)*Seed.curve27 a x) lam :=
  Charge.all_penalties path_000_453 boundary

/-- In fact every sufficiently small scale works, uniformly for
penalties in any prescribed bounded interval. -/
theorem common_window :
    ∃ a : ℝ, Seed.Root a ∧ ∃ ε : ℝ, 0<ε ∧
      ∀ c lam : ℝ, 0<c → |lam*(c*8)^2| < ε →
        Migrates (fun x => (c:ℂ)*Seed.curve27 a x) lam := by
  obtain ⟨a,g,ε,he,d⟩ := Charge.window path_000_453 boundary
  exact ⟨a,g,ε,he,fun c lam hc h => (d c lam hc h).classical⟩

#print axioms penalized_migration
end MigrationWitness
