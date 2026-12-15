import Migration.PointHeight

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A scalar surrogate of the radius. Neither exponentials nor
logarithms enter its differential test. -/
structure ScaleTest (F : ℕ → AngularPiece) (r : ℕ → ℝ → ℝ) : Prop where
  start : r 453 (F 453).S = 8
  join : ∀ i < 453, r i (F i).S = r (i+1) 0
  diff : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, DifferentiableAt ℝ (r i) s
  band : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, 38/5 ≤ r i s ∧ r i s ≤ 149/10
  rate : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S,
    (F i).S * |deriv (r i) s - r i s * logRate ((F i).f s)| ≤ 1/10^10
  last : r 0 0 ≤ 869/100

/-- The log radius is independent of the prescribed center. -/
theorem inherited (F : ℕ → AngularPiece) (i : ℕ) :
    (input F i).ℓ = (AngularPiece.right F 453 i).ℓ := by
  suffices h : ∀ n, (trace F 453 Seed.anchor n).ℓ = (AngularPiece.trace F 453 n).ℓ from h _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,AngularPiece.trace,finish,finish,logScale,logScale,ih]

namespace ScaleTest
variable {F : ℕ → AngularPiece} {r : ℕ → ℝ → ℝ} (w : ScaleTest F r)
    {i : ℕ} {s : ℝ}
include w

theorem positive (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) : 0 < r i s :=
  lt_of_lt_of_le (by norm_num) (w.band i hi s hs).1

theorem log_diff (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    HasDerivAt (fun u => Real.log (r i u)-Real.log 8) (deriv (r i) s / r i s) s :=
  ((w.diff i hi s hs).hasDerivAt.log (w.positive hi hs).ne').sub_const _

theorem log_rate (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    |logRate ((F i).f s) - deriv (fun u => Real.log (r i u)-Real.log 8) s| ≤
      (2/10^11)/(F i).S := by
  have rp := w.positive hi hs
  have sp := (F i).size
  have t := w.rate i hi s hs
  have a := (w.band i hi s hs).1
  rw [(w.log_diff hi hs).deriv,abs_sub_comm,div_sub' rp.ne',abs_div,abs_of_pos rp,
    div_le_div_iff₀ rp sp]
  rw [mul_comm _ (F i).S]
  linarith only [a,t]

end ScaleTest

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.inherited
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.positive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.log_diff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.log_rate
