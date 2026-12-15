import Migration.PointStart

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel

/-- A scalar comparison along a single label. Only the increments of
z on individual pieces enter the estimate. -/
structure Probe (F : ℕ → AngularPiece) (z : ℕ → ℝ → ℝ) : Prop where
  start : 5652428/10^8 ≤ z 453 (F 453).S
  join : ∀ i < 453, z (i+1) 0 ≤ z i (F i).S
  diff : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, DifferentiableAt ℝ (z i) s
  rate : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, (F i).S * |deriv (z i) s +
    (F i).radius (input F i) s * liftRate ((F i).f s)| ≤ 1/10^6
  last : z 0 0 ≤ -(2811/1000)

variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {z : ℕ → ℝ → ℝ}
    (p : Probe F z) (e : Errors F k) (b : BillCap (path F) k)
    (join : ∀ i < 453, (F i).f (F i).S = (F (i+1)).f 0)
    (rad : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, (F i).radius (input F i) s ≤ 15)
include p e b join rad

theorem Probe.passed (i : ℕ) (hi : i ≤ 453) :
    mark F i 0 - z i 0 ≤ (454 - (i:ℝ))*(2/10^6) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have v := step_mark e b (le_refl 453) (rad _ le_rfl) (p.diff _ le_rfl) (p.rate _ le_rfl)
    have a : mark F 453 (F 453).S = Seed.anchor.im :=
      congrArg Complex.im (base_point F 453 Seed.anchor)
    norm_num
    linarith only [v,a,initial_height.2,p.start]
  | of_succ j hj ih =>
    have v := step_mark e b hj.le (rad _ hj.le) (p.diff _ hj.le) (p.rate _ hj.le)
    have a : mark F j (F j).S = mark F (j+1) 0 :=
      congrArg Complex.im (joins F 453 Seed.anchor hj (join _ hj)).anchor
    push_cast at ih
    linarith only [v,a,p.join j hj,ih]

theorem Probe.terminal : ((path F 0).b 0).im ≤ -(281/100) := by
  have h := p.passed e b join rad 0 (by decide)
  change mark F 0 0 ≤ _
  norm_num at h
  linarith only [h,p.last]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Probe.passed
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Probe.terminal
