import MigrationVerified
import PenalizedMigration.BasinAnswer

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge.Basin Charge
set_option maxHeartbeats 600000

/-- The shape neighbourhood is independent of the penalty. A common
scale bound works for all shapes and all penalties in a bounded range. -/
theorem penalized_open :
    ∃ a, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      Four.Within (Seed.curve27 a) ε (Seed.curve27 a) ∧
      ∀ B : ℝ, 0 ≤ B → ∃ s : ℝ, 0 < s ∧
        ∀ γ, Four.Within (Seed.curve27 a) ε γ →
        ∀ c lam : ℝ, 0<c → c<s → |lam| ≤ B → Migrates (fun x => (c:ℂ)*γ x) lam := by
  obtain ⟨a,p,e,pos,self,_,all⟩ := Charge.Basin.neighbourhood path_000_453 boundary
  exact ⟨a,p,e,pos,self,all⟩

#print axioms penalized_open
end MigrationWitness
