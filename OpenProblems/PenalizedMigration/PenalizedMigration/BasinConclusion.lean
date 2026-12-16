import PenalizedMigration.BasinSelf
import PenalizedMigration.BasinSeed

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed AngularPiece.Discount AngularPiece.Discount.Grid.Bounds.ProductTest

variable {x y : Assembly.Boundary}

theorem shape (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y)
    {a : ℝ} (p : Seed.Root a) :
    ∃ δ : ℝ, 0 < δ ∧ Close (Seed.curve27 a) 8 δ (Seed.curve27 a) ∧
      RadiusLaw (Seed.curve27 a) 8 δ ∧ Penalties (Seed.curve27 a) 8 δ := by
  have good := carrier_stable (from_chain chain ends p) (by norm_num)
    (Seed.start_periodic a) (fun u => lt_of_lt_of_le (by norm_num) (p.above u))
  obtain ⟨δ,pos,m,b⟩ := geometric (seed_chart p) good
  exact ⟨δ,pos,(seed_chart p).close pos,m,b⟩

/-- The physical free solution starts at the prescribed, possibly
nonuniformly labelled immersion. It crosses strictly before the end
of the time interval on which its normal velocity is certified. -/
theorem free_intrinsic (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ δ : ℝ, 0 < δ ∧ Close (Seed.curve27 a) 8 δ (Seed.curve27 a) ∧
      ∀ γ, Close (Seed.curve27 a) 8 δ γ → Migrates γ 0 := by
  obtain ⟨a,p⟩ := Seed.root_exists
  obtain ⟨δ,pos,c,m,_⟩ := shape chain ends p
  exact ⟨a,p,δ,pos,c,fun _ q => m.free pos q⟩

/-- For any prescribed bounded range of physical penalties, a single
scale cutoff works simultaneously on this same neighbourhood. -/
theorem penalized_intrinsic (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ δ : ℝ, 0 < δ ∧ Close (Seed.curve27 a) 8 δ (Seed.curve27 a) ∧
      RadiusLaw (Seed.curve27 a) 8 δ ∧ Penalties (Seed.curve27 a) 8 δ := by
  obtain ⟨a,p⟩ := Seed.root_exists
  exact ⟨a,p,shape chain ends p⟩

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.shape
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.free_intrinsic
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.penalized_intrinsic
