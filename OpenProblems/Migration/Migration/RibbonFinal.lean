import Migration.RibbonLocal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A reference-curve witness requiring only local operations on
the angle and three trial fields, plus the scalar boundary tests. -/
structure Witness (a : ℝ) where
  F : ℕ → AngularPiece
  r : ℕ → ℝ → ℝ
  z : ℕ → ℝ → ℝ
  b : ℕ → Record
  widths : Mesh F
  initial : (F 453).f (F 453).S = Seed.phi a
  join : ∀ i < 453, (F i).f (F i).S = (F (i+1)).f 0
  deviation : (∫ x in (0:ℝ)..period, Target.deviation (path F 0) x ^ 2) ≤ period * (1/800)^2
  rows : ∀ i ≤ 453, Check (F i) (K i) (limit i) (r i) (z i) (b i)
  rstart : r 453 (F 453).S = 8
  rjoin : ∀ i < 453, r i (F i).S = r (i+1) 0
  rlast : r 0 0 ≤ 869/100
  zstart : 5652428/10^8 ≤ z 453 (F 453).S
  zjoin : ∀ i < 453, z (i+1) 0 ≤ z i (F i).S
  zlast : z 0 0 ≤ -(2811/1000)

namespace Witness
variable {a : ℝ} (w : Witness a)

def data : Grid.Data a where
  F := w.F
  r := w.r
  z := w.z
  widths := w.widths
  initial := w.initial
  join := w.join
  mirror := fun i hi s hs => ((w.rows i hi).slice s hs).mirror
  deviation := w.deviation
  defect := fun i hi _ hs _ hx => (w.rows i hi).defect hs hx
  size := ⟨w.rstart,w.rjoin,fun i hi => (w.rows i hi).rdiff,fun i hi => (w.rows i hi).band,
    fun i hi _ hs => (w.rows i hi).log_test hs,w.rlast⟩
  position := ⟨w.zstart,w.zjoin,fun i hi => (w.rows i hi).zdiff,fun i hi => (w.rows i hi).phase,
    fun i hi _ hs => (w.rows i hi).point_test hs,w.zlast⟩

include w in
theorem crossing (h : Seed.Root a) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  w.data.crossing h

end Witness

theorem sufficient (go : ∀ a, Seed.Root a → Nonempty (Witness a)) :
    ∃ a, Seed.Root a ∧ ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  Grid.sufficient fun a ha => (go a ha).map Witness.data

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Witness.data
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Witness.crossing
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.sufficient
