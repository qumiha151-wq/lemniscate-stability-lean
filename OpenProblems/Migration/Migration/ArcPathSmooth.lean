import Migration.PackedTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem weight_smooth (p : Arc) (j : Fin p.tail.length) :
    ContDiff ℝ ∞ (fun t => p.weight t j) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 1-2*t) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have e : ContDiff ℝ ∞ (fun t : ℝ => if j.val%2=0 then 1 else 1-2*t) := by
    by_cases g : j.val%2=0
    · simp only [if_pos g]; exact contDiff_const
    · simp only [if_neg g]; exact h
  exact contDiff_const.mul (((path_smooth_all _).comp h).sub e)

theorem arc_smooth (p : Arc) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (p.row n)) := by
  have r (t : Table) : ContDiff ℝ ∞ (fun x : ℝ × ℝ => realPart (jet t n) x.2) :=
    (SpectralCap.smooth _).comp contDiff_snd
  have e (j : Fin p.tail.length) : ContDiff ℝ ∞ (fun x : ℝ × ℝ => p.weight x.1 j) :=
    (weight_smooth p j).comp contDiff_fst
  exact ((contDiff_fst.mul (r p.l)).add ((contDiff_const.sub contDiff_fst).mul (r p.r))).add
    (ContDiff.sum (fun i _ => (e i).mul (r _)))

namespace Piece
variable {n m : ℕ} (u : Piece n m)

theorem smooth (c : ℝ) : ContDiff ℝ ∞ (Function.uncurry (u.F c)) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => u.a.row 0 x.1 x.2) := arc_smooth _ _
  unfold Function.uncurry F Arc.angle Arc.pure
  fun_prop

theorem mirror (o : u.a.odd) (c s : ℝ) : Square.Reflected (u.F c s) := by
  refine ⟨-Real.pi,fun x => ?_⟩
  simp only [F,Arc.angle,Arc.pure,show period/2 = Real.pi by unfold period;ring,
    u.a.reflected o,Real.sin_add_pi]
  ring

theorem per (o : u.a.odd) (c s : ℝ) : Function.Periodic (u.F c s) period :=
  (u.mirror o c s).periodic

end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.arc_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.mirror
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.per
