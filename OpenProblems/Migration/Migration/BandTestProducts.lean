import Migration.BandTestRate

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Metadata for a complex product. The entries a and b supply
its two actual integer values. -/
def merge (p q : StatsPair) (a b : ℤ) : StatsPair :=
  let deg (x y : Stats) := x.deg+y.deg
  let cost (x y : Stats) := (deg x y+1)*(x.cap*y.cap)
  (⟨max (deg p.1 q.1) (deg p.2 q.2),cost p.1 q.1+cost p.2 q.2,a⟩,
   ⟨max (deg p.1 q.2) (deg p.2 q.1),cost p.1 q.2+cost p.2 q.1,b⟩)

def diagonal (p : StatsPair) :=
  let a := p.1.val
  let b := p.2.val
  merge p p ((a+b)*(a-b)) (2*(a*b))

def joint (p q : StatsPair) :=
  let a := p.1.val
  let b := p.2.val
  let c := q.1.val
  let d := q.2.val
  let x := a*c
  let y := b*d
  merge p q (x-y) ((a+b)*(c+d)-x-y)

theorem diagonal_eq (p : StatsPair) : diagonal p = timesPair p p := by
  simp only [diagonal,merge,timesPair,Stats.add,Stats.mul,Stats.neg]
  congr 2 <;> ring

theorem joint_eq (p q : StatsPair) : joint p q = timesPair p q := by
  simp only [joint,merge,timesPair,Stats.add,Stats.mul,Stats.neg]
  congr 2
  ring

structure Limits where
  j : ℕ
  h : ℕ
  z : ℕ

def Limits.errors (l : Limits) (w n : ℕ) : Errors :=
  ⟨⟨w,l.j⟩,⟨w,(4*n+2)*l.j⟩,⟨w,l.h⟩,⟨w,l.z⟩⟩

theorem sufficient {n m : ℕ} {u : Piece n m} {l : Limits} {w : ℕ}
    (f : u.FitsAll) (a : (Error.mk w l.j).accepts u.J = true)
    (b : (Error.mk w l.h).accepts u.H = true) (c : (Error.mk w l.z).accepts u.Z = true) :
    u.Checks (l.errors w n) := by
  refine ⟨f,a,fun s hs x => ?_,b,c⟩
  have z := slope f a hs x
  simp only [Limits.errors,Errors.slope,Nat.cast_mul]
  simpa only [Nat.cast_mul] using z

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.diagonal_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.joint_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.sufficient
