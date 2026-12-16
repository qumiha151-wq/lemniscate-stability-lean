import PenalizedMigration.BasinScale

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed AngularPiece.Discount AngularPiece.Discount.Grid.Bounds.ProductTest

private theorem fixed_slice {f : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry f)) (a : ℝ) :
    ContDiff ℝ ∞ (f a) :=
  h.comp ((contDiff_const (c:=a)).prodMk contDiff_id)

theorem seed_chart {a : ℝ} (p : Seed.Root a) :
    Chart (Seed.curve27 a) 8 (Seed.phi a) := by
  refine ⟨by norm_num,Seed.start_periodic a,(Seed.phi_reflected a).periodic,
      fixed_slice (f:=Seed.phi) Seed.phi_smooth a,?_⟩
  intro x
  simpa only [Complex.ofReal_ofNat] using p.velocity x

variable {x y : Assembly.Boundary}

/-- The only trajectory data used are the original boundary conditions
and chain. The whole neighbourhood is controlled analytically. -/
theorem seed (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y)
    {a : ℝ} (p : Seed.Root a) :
    ∃ δ : ℝ, 0 < δ ∧
      Nearby (Seed.curve27 a 0) 8 (Seed.phi a) δ (Seed.curve27 a) 8 (Seed.phi a) ∧
      Uniform (Seed.curve27 a 0) 8 (Seed.phi a) δ ∧
      FreeBall (Seed.curve27 a 0) 8 (Seed.phi a) δ ∧
      PenaltyBall (Seed.curve27 a 0) 8 (Seed.phi a) δ := by
  have good := carrier_stable (from_chain chain ends p) (by norm_num)
    (Seed.start_periodic a) (fun u => lt_of_lt_of_le (by norm_num) (p.above u))
  obtain ⟨δ,pos,all⟩ := choose_lift good (seed_chart p)
  exact ⟨δ,pos,at_reference (seed_chart p) pos,all,all.free pos,all.penalties pos⟩

theorem free (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ δ : ℝ, 0 < δ ∧ FreeBall (Seed.curve27 a 0) 8 (Seed.phi a) δ := by
  obtain ⟨a,p⟩ := Seed.root_exists
  obtain ⟨δ,pos,_,_,q,_⟩ := seed chain ends p
  exact ⟨a,p,δ,pos,q⟩

theorem penalized (chain : Assembly.Chain 0 454 x y) (ends : Assembly.Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ δ : ℝ, 0 < δ ∧
      Uniform (Seed.curve27 a 0) 8 (Seed.phi a) δ ∧
      PenaltyBall (Seed.curve27 a 0) 8 (Seed.phi a) δ := by
  obtain ⟨a,p⟩ := Seed.root_exists
  obtain ⟨δ,pos,_,q,_,u⟩ := seed chain ends p
  exact ⟨a,p,δ,pos,q,u⟩

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.seed
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.free
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.penalized
