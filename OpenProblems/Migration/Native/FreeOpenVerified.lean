import MigrationVerified
import PenalizedMigration.BasinAnswer

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge.Basin Charge
set_option maxHeartbeats 600000

/-- A neighbourhood of the explicit closed seed migrates under free
elastic flow, with no rescaling of the initial curves. -/
theorem free_open :
    ∃ a, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      Four.Within (Seed.curve27 a) ε (Seed.curve27 a) ∧
      ∀ γ, Four.Within (Seed.curve27 a) ε γ → Migrates γ 0 := by
  obtain ⟨a,p,e,pos,self,all,_⟩ := Charge.Basin.neighbourhood path_000_453 boundary
  exact ⟨a,p,e,pos,self,all⟩

#print axioms free_open
end MigrationWitness
