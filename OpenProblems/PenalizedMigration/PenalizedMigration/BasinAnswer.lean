import PenalizedMigration.BasinOrdinary
import PenalizedMigration.BasinConclusion

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed AngularPiece.Discount AngularPiece.Discount.Grid.Bounds.ProductTest

/-- Only the certified reference flow enters this theorem. All its
neighbours are treated by the same analytical argument. -/
theorem neighbourhood {x y : Assembly.Boundary}
    (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ ε : ℝ, 0 < ε ∧
      Four.Within (Seed.curve27 a) ε (Seed.curve27 a) ∧
      (∀ γ, Four.Within (Seed.curve27 a) ε γ → Migrates γ 0) ∧
      (∀ B : ℝ, 0 ≤ B → ∃ s : ℝ, 0 < s ∧
        ∀ γ, Four.Within (Seed.curve27 a) ε γ →
        ∀ c lam : ℝ, 0<c → c<s → |lam| ≤ B → Migrates (fun x => (c:ℂ)*γ x) lam) := by
  obtain ⟨a,p⟩ := Seed.root_exists
  have good := carrier_stable (from_chain chain ends p) (by norm_num)
    (Seed.start_periodic a) (fun u => lt_of_lt_of_le (by norm_num) (p.above u))
  exact ⟨a,p,Four.open_ball (seed_chart p) good⟩

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.neighbourhood
