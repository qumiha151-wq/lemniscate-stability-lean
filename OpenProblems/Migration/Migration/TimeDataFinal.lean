import Migration.TimeDataTraces

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

def upper (a : Coeff m) (d : ℕ) : ℚ := (size a:ℚ) / d

theorem max_bound (a : Coeff m) {d : ℕ} (hd : 0 < (d:ℝ)) {s : ℝ} (h : s ∈ Icc 0 1) :
    |eval a d s| ≤ (upper a d:ℝ) := by
  rw [eval,abs_div,abs_of_pos hd,upper]
  push_cast
  exact div_le_div_of_nonneg_right (total a h) hd.le

namespace Sample
variable {p : Piece n m} (b : Sample p)

def cap : ℚ := upper b.t unit + (upper b.v unit)^3/2 + upper (evenSample p) scaleA +
    upper b.v unit * upper b.w unit

namespace Good
variable {b} {δ : ℝ} (a : b.Good δ)
include a

theorem charge {s : ℝ} (h : s ∈ Icc 0 1) : Spin.charge p s ≤ (b.cap:ℝ) := by
  rw [Spin.charge,jet_value (p:=p) a.t,jet_value (p:=p) a.v,jet_value (p:=p) a.w,
    ramp_value,Sample.cap]
  push_cast
  have v := max_bound b.v unit_pos h
  have u := max_bound b.w unit_pos h
  have t := max_bound b.t unit_pos h
  have r := max_bound (evenSample p) scale_pos h
  exact add_le_add (add_le_add (add_le_add t (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) v 3) (by norm_num))) r)
    (mul_le_mul v u (abs_nonneg _) ((abs_nonneg _).trans v))

theorem vertical (u v : ℝ → ℝ) (s : ℝ) : Spin.vertical p u v s =
    -(eval b.t unit s + eval b.v unit s^3/2)*v s -
      (eval (evenSample p) scaleA s - eval b.v unit s*eval b.w unit s)*u s := by
  rw [Spin.vertical,jet_value (p:=p) a.t,jet_value (p:=p) a.v,jet_value (p:=p) a.w,ramp_value]

end Good
end Sample

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.max_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.Good.charge
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.Good.vertical
