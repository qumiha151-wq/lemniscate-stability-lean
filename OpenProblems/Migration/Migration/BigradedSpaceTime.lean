import Migration.BigradedPanel

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Room
variable {p : Arc} {n m : ℕ} (r : Room p n m) {s t : ℝ} (c : Real.cos t = 1-2*s)
include r c

theorem raw (W j : ℕ) (x : ℝ) :
    Codes W t x (2*n+1) m (2*n+1) (rawCode W n m j p) ((4*p.row j s x:ℝ):ℂ) := by
  have mm : 1 ≤ m := by have u := r.time;omega
  have left := (table_code r.odd.1 r.lo W j t x).edge c mm (-1)
  have right := (table_code r.odd.2.1 r.hi W j t x).edge c mm 1
  have g (i : Fin p.tail.length) := (table_code (r.odd.2.2 i) (r.rem i) W j t x).tail c (r.slot i)
  have a := (left.plus right).plus (Codes.join
    (f:=fun i : Fin p.tail.length => onTail W m i.val (table n j (p.tail.get i)))
    (g:=fun i => 8*pathWeight i.val (1-2*s)*realPart (jet (p.tail.get i) j) x) g)
  unfold rawCode
  convert a using 1
  simp only [Arc.row,Arc.weight,←Complex.ofReal_add]
  apply congrArg Complex.ofReal
  rw [mul_add,Finset.mul_sum]
  congr 1
  · push_cast
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem speed (W j : ℕ) (x : ℝ) :
    Codes W t x (2*n+1) m (2*n+1) (rateCode W n m j p) ((4*rawRate p j s x:ℝ):ℂ) := by
  have left := table_code r.odd.1 r.lo W j t x
  have right := table_code r.odd.2.1 r.hi W j t x
  have g (i : Fin p.tail.length) := (table_code (r.odd.2.2 i) (r.rem i) W j t x).tail_rate c (r.slot i)
  have e := (((left.sub right).delayed m).scale 4).plus (Codes.join
    (f:=fun i : Fin p.tail.length => onSlope W m i.val (table n j (p.tail.get i)))
    (g:=fun i => 4*rate i.val s*realPart (jet (p.tail.get i) j) x) g)
  unfold rateCode
  convert e using 1
  rw [rawRate,mul_add,Finset.mul_sum,Complex.ofReal_add]
  congr 1
  · push_cast; rfl
  · apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro i _
    ring

end Room

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Room.raw
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Room.speed
