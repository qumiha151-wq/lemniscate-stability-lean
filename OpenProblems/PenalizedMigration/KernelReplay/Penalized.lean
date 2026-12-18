import Chain
import PenalizedMigration.BasinAnswer

namespace Verification.Penalized
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed Charge.Basin Charge

/-- The shape is chosen before the positive penalty. -/
theorem penalized_migration :
    ∃ a : ℝ, Seed.Root a ∧ ∀ lam : ℝ, 0 < lam →
      ∃ c : ℝ, 0 < c ∧ Migrates (fun x => (c:ℂ)*Seed.curve27 a x) lam :=
  Charge.all_penalties whole endpoints

/-- One shape works through the full dimensionless window. -/
theorem common_window :
    ∃ a : ℝ, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ c lam : ℝ, 0 < c → |lam*(c*8)^2| < ε →
        Migrates (fun x => (c:ℂ)*Seed.curve27 a x) lam := by
  obtain ⟨a,g,ε,he,d⟩ := Charge.window whole endpoints
  exact ⟨a,g,ε,he,fun c lam hc h => (d c lam hc h).classical⟩

/-- For any fixed bound on the penalty, every sufficiently small
scale works on the entire indicated C⁴ neighbourhood. -/
theorem penalized_open :
    ∃ a, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      Four.Within (Seed.curve27 a) ε (Seed.curve27 a) ∧
      ∀ B : ℝ, 0 ≤ B → ∃ s : ℝ, 0 < s ∧
        ∀ γ, Four.Within (Seed.curve27 a) ε γ →
        ∀ c lam : ℝ, 0 < c → c < s → |lam| ≤ B → Migrates (fun x => (c:ℂ)*γ x) lam := by
  obtain ⟨a,p,e,pos,self,_,all⟩ := Charge.Basin.neighbourhood whole endpoints
  exact ⟨a,p,e,pos,self,all⟩

#print axioms penalized_migration
#print axioms common_window
#print axioms penalized_open
end Verification.Penalized
