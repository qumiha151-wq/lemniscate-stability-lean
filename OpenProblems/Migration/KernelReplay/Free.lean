import Chain
import PenalizedMigration.BasinAnswer

namespace Verification.Free
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge.Basin Charge

/-- The time parameter is physical, and the velocity is purely normal. -/
theorem free_normal_migration :
    ∃ a : ℝ, Seed.Root a ∧ Migrates (Seed.curve27 a) 0 :=
  Charge.free_normal whole endpoints

/-- This conclusion persists throughout an unscaled C⁴ neighbourhood. -/
theorem free_open :
    ∃ a, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      Four.Within (Seed.curve27 a) ε (Seed.curve27 a) ∧
      ∀ γ, Four.Within (Seed.curve27 a) ε γ → Migrates γ 0 := by
  obtain ⟨a,p,e,pos,self,all,_⟩ := Charge.Basin.neighbourhood whole endpoints
  exact ⟨a,p,e,pos,self,all⟩

#print axioms free_normal_migration
#print axioms free_open
end Verification.Free
