import Migration.SpinTestBound

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Finset

def step (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => let a := step q n; (-q*a.2,q*a.1)

def start (q : ℚ) : ℚ × ℚ :=
  (∑ j ∈ range 24, (step q j).1/j.factorial,∑ j ∈ range 24, (step q j).2/j.factorial)

def anchor (q u v : ℚ) : Bool :=
  let z := start q
  decide (|u-z.1|+|v-z.2| ≤ 1/10^10)

theorem step_spec (q : ℚ) (n : ℕ) :
    ((q:ℂ)*Complex.I)^n = ((step q n).1:ℂ) + ((step q n).2:ℂ)*Complex.I := by
  induction n with
  | zero => simp [step]
  | succ n h =>
    rw [pow_succ,h,step]
    dsimp only
    push_cast
    linear_combination ((step q n).2:ℂ)*(q:ℂ)*Complex.I_sq

theorem start_spec (q : ℚ) :
    turns (q:ℝ) = ((start q).1:ℂ) + ((start q).2:ℂ)*Complex.I := by
  unfold turns start
  push_cast
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step_spec]
  ring

theorem anchor_spec {q u v : ℚ} (a : anchor q u v = true) :
    |(u:ℝ)-(turns (q:ℝ)).re|+|(v:ℝ)-(turns (q:ℝ)).im| ≤ 1/10^10 := by
  have e : |u-(start q).1|+|v-(start q).2| ≤ 1/10^10 := of_decide_eq_true a
  rw [start_spec]
  simpa using (Rat.cast_le (K:=ℝ)).mpr e

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.step_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.start_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.anchor_spec
