import Migration.TimeCalcInput

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

abbrev Track := Coeff 13
def base : ℕ := 2^64

theorem base_pos : 0 < (base:ℝ) := by unfold base;positivity

def point {m : ℕ} (a : Coeff m) (d : ℕ) (t : ℤ) := (value a t:ℚ)/d

theorem zero_eval {m : ℕ} (a : Coeff m) (d : ℕ) :
    eval a d 0 = (point a d 1:ℝ) := by simp only [eval,point,at_zero,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_natCast]

theorem one_eval {m : ℕ} (a : Coeff m) (d : ℕ) :
    eval a d 1 = (point a d (-1):ℝ) := by simp only [eval,point,at_one,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_natCast]

def read (a : Track) := eval a base

def block (a : Track) := Block.series a base
def diff (a : Track) := Block.speed a base

theorem read_spec (a : Track) : (block a).Models (read a) :=
  Block.series_spec a base_pos

theorem diff_spec (a : Track) : (diff a).Models (deriv (read a)) :=
  Block.speed_spec a base_pos

theorem smooth {m : ℕ} (a : Coeff m) (d : ℕ) : Differentiable ℝ (eval a d) :=
  fun s => (derivative a d s).differentiableAt

def inside (a : Track) :=
  decide ((38:ℚ)/5 ≤ (lo a:ℚ)/base ∧ (hi a:ℚ)/base ≤ 149/10)

theorem band {a : Track} (h : inside a = true) {s : ℝ} (hs : s ∈ Icc 0 1) :
    38/5 ≤ read a s ∧ read a s ≤ 149/10 := by
  have z : (38:ℚ)/5 ≤ (lo a:ℚ)/base ∧ (hi a:ℚ)/base ≤ 149/10 := of_decide_eq_true h
  obtain ⟨l,r⟩ := box a hs
  have b : 38/5 ≤ (lo a:ℝ)/base := by simpa using (Rat.cast_le (K:=ℝ)).mpr z.1
  have c : (hi a:ℝ)/base ≤ 149/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr z.2
  exact ⟨b.trans (div_le_div_of_nonneg_right l base_pos.le),
    (div_le_div_of_nonneg_right r base_pos.le).trans c⟩

structure Frame where
  u : Track
  v : Track
  r : Track
  z : Track

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.zero_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.one_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.read_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.diff_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.band
