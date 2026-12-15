import Migration.ArcPathSmooth

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem normalized {S s : ℝ} (p : 0 < S) (h : s ∈ Icc 0 S) :
    s/S ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg h.1 p.le,(div_le_one p).mpr h.2⟩

theorem time_scale {f : ℝ → ℝ} {S s : ℝ} (p : 0 < S)
    (d : DifferentiableAt ℝ f (s/S)) (y : ℝ) :
    S * |deriv (fun x => f (x/S)) s + y| = |deriv f (s/S) + S*y| := by
  have h : HasDerivAt (fun x => f (x/S)) (deriv f (s/S)*(1/S)) s :=
    d.hasDerivAt.comp s ((hasDerivAt_id' s).div_const S)
  rw [h.deriv,←abs_of_pos p,←abs_mul,abs_of_pos p]
  congr 1
  field_simp

namespace Piece
variable {n m : ℕ} (u : Piece n m)

structure Regular (c : ℝ) : Prop where
  pos : 0 < u.S
  odd : u.a.odd
  nc : ∀ s ∈ Icc 0 1, ∃ x y, u.F c s x ≠ u.F c s y

variable {u} {c : ℝ}

def path (h : u.Regular c) : AngularPiece where
  S := u.S
  f := fun s => u.F c (s/u.S)
  size := h.pos
  sf := (u.smooth c).comp ((contDiff_fst.div_const u.S).prodMk contDiff_snd)
  pf := fun _ => u.per h.odd c _
  nc := fun _ g => h.nc _ (normalized h.pos g)

theorem left (h : u.Regular c) :
    (path h).f (path h).S = fun x => realPart u.a.l x/unit-c*Real.sin x-Real.pi/2 := by
  funext x
  change u.F c (u.S/u.S) x = _
  rw [div_self h.pos.ne',F,Arc.angle,Arc.pure,Arc.row_left,jet,mul_one]

theorem right (h : u.Regular c) :
    (path h).f 0 = fun x => realPart u.a.r x/unit-Real.pi/2 := by
  funext x
  change u.F c (0/u.S) x = _
  rw [zero_div,F,Arc.angle,Arc.pure,Arc.row_right,jet,mul_zero,zero_mul,sub_zero]

theorem scale (h : u.Regular c) (s x y : ℝ) :
    (path h).S * |deriv (fun t => (path h).f t x) s+y| =
    |deriv (fun t => u.F c t x) (s/u.S) + u.S*y| :=
  time_scale (f:=fun t => u.F c t x) h.pos (u.time c _ x).differentiableAt y

end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.time_scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.path
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.left
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.right
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.scale
