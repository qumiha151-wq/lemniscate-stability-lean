import Migration.TargetRegion

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel Flow

/-- Existence of a path of scalar data with fixed initial values
and three terminal scalar tests. -/
structure Path (P : ℕ → Panel) (k : ℕ → ℝ) (a : ℝ) : Prop extends MirrorPath P k where
  start_radius : (P 453).ρ (P 453).S = 8
  phase : (P 453).f (P 453).S = Seed.phi a
  start_point : (P 453).b (P 453).S = Seed.anchor
  terminal : Region (P 0)

variable {P : ℕ → Panel} {k : ℕ → ℝ} {a : ℝ}

theorem Path.arrives (h : Path P k a) : Seed.Arrives P a :=
  ⟨h.start_radius,h.phase,h.start_point,h.terminal.radius.trans (by norm_num),
    h.terminal.below (h.close 0 (by decide) 0 (P 0).start)⟩

theorem Path.crossing (h : Path P k a) (r : Seed.Root a) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧ (∀ x, 1/100 ≤ (B.position 0 x).im) ∧
      ∀ x, (B.position T x).im < -(1/1000) :=
  r.crossing h.toMirrorPath h.arrives

theorem sufficient (go : ∀ a, Seed.Root a → ∃ P k, Path P k a) :
    ∃ a, Seed.Root a ∧ ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) := by
  obtain ⟨a,r⟩ := Seed.root_exists
  obtain ⟨P,k,h⟩ := go a r
  exact ⟨a,r,h.crossing r⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.Path.arrives
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.Path.crossing
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.sufficient
