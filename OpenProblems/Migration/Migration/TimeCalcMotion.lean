import Migration.TimeCalcRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Frame
open Block
variable {m n : ℕ} {p : Piece n m} (x : Frame) (a : Sample p)

def vertical :=
  let b := series a.v unit
  let g := (series a.t unit).plus (((b.times b).times b).factor 1 2)
  let f := (series (evenSample p) scaleA).minus (b.times (series a.w unit))
  ((g.factor (-1) 1).times (block x.v)).minus (f.times (block x.u))

def sizeError (p : Piece n m) :=
  (diff x.r).minus (interval p ((block x.r).times (mean p)))

def heightError :=
  (diff x.z).plus (interval p ((block x.r).times (x.vertical a)))

variable {a} {δ : ℝ}

theorem vertical_spec (h : a.Good δ) :
    (x.vertical a).Models (Spin.vertical p (read x.u) (read x.v)) := by
  have b := series_spec a.v unit_pos
  have g := (series_spec a.t unit_pos).plus
    (((b.times b).times b).factor 1 (d:=2) (by norm_num))
  have f := (series_spec (evenSample p) scale_pos).minus (b.times (series_spec a.w unit_pos))
  apply (((g.factor (-1) (d:=1) (by norm_num)).times (read_spec x.v)).minus
    (f.times (read_spec x.u))).congr
  intro s
  rw [h.vertical]
  push_cast
  ring

theorem size_spec (p : Piece n m) :
    (x.sizeError p).Models (fun s => deriv (read x.r) s-p.S*(read x.r s*p.M s)) :=
  (diff_spec x.r).minus (((read_spec x.r).times (mean_spec p)).interval p)

theorem height_spec (h : a.Good δ) :
    (x.heightError a).Models (fun s => deriv (read x.z) s+
      p.S*(read x.r s*Spin.vertical p (read x.u) (read x.v) s)) :=
  (diff_spec x.z).plus (((read_spec x.r).times (x.vertical_spec h)).interval p)

end Frame

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.vertical_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.size_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.height_spec
