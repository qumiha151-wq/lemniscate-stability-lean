import Migration.GridResidual

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The as-yet uninstantiated phase and the two one-dimensional
functions. All clock, mesh, discount and adjacency conditions are
theorems about the given table. -/
structure Data (a : ℝ) where
  F : ℕ → AngularPiece
  r : ℕ → ℝ → ℝ
  z : ℕ → ℝ → ℝ
  widths : Mesh F
  initial : (F 453).f (F 453).S = Seed.phi a
  join : ∀ i < 453, (F i).f (F i).S = (F (i+1)).f 0
  mirror : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, Square.MirrorCheck (K i) ((F i).f s)
  deviation : (∫ x in (0:ℝ)..period, Target.deviation (path F 0) x ^ 2) ≤ period * (1/800)^2
  defect : UniformError F
  size : ScaleTest F r
  position : PointTest F r z

variable {a : ℝ} (d : Data a)

theorem Data.duration : ∑ i ∈ Finset.range 454, (d.F i).S = 1/1024 := by
  rw [← span_eq]
  exact Finset.sum_congr rfl fun i hi => d.widths i (by
    rw [Finset.mem_range] at hi; omega)

theorem Data.travel (h : Seed.Root a) : Travel d.F K a := by
  refine ⟨h,d.initial,d.join,fun _ hi => roots hi,?_,fun _ hi => ratio hi,d.mirror,d.deviation⟩
  intro i hi
  rw [d.widths i hi]
  exact mesh hi

include d in
theorem Data.crossing (h : Seed.Root a) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  d.position.crossing (d.travel h) d.size (errors d.widths d.defect)

theorem sufficient (yes : ∀ a, Seed.Root a → Nonempty (Data a)) :
    ∃ a, Seed.Root a ∧ ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) := by
  obtain ⟨a,h⟩ := Seed.root_exists
  obtain ⟨g⟩ := yes a h
  exact ⟨a,h,g.crossing h⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Data.duration
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Data.travel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Data.crossing
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.sufficient
