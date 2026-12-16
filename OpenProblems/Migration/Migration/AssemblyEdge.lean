import Migration.AssemblyBoundary
import Migration.BudgetTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

structure PieceData where
  p : AngularPiece
  r : ℝ → ℝ
  z : ℝ → ℝ
  b : Record

structure Valid (a : ℝ) (i : ℕ) (x y : Boundary) (u : PieceData) : Prop where
  duration : u.p.S = width i
  checked : Check u.p (K i) (limit i) u.r u.z u.b
  finish : u.p.f 0 = x.angle 0
  start : u.p.f u.p.S = y.angle (correction a i)
  r0 : u.r 0 = x.radius
  z0 : u.z 0 = x.height
  r1 : u.r u.p.S = y.radius
  z1 : u.z u.p.S = y.height

/-- The first boundary of an edge is its terminal boundary in physical time. -/
def Edge (i : ℕ) (x y : Boundary) :=
  ∀ a, Seed.Root a → ∃ u, Valid a i x y u

variable {n m : ℕ} (p : Piece n m) (b : Budget.Data p) (e : Errors)
    (i : ℕ) (x y : Boundary)

def test :=
  decide (i ≤ 453) && decide (p.d=(slot i).1) &&
  x.agrees p.a.r b.frame 1 && y.agrees p.a.l b.frame (-1) &&
  b.accepts e (error i) (cap i) (quota i)

variable {p b e i x y}

theorem edge (u : p.Checks e) (t : test p b e i x y = true) : Edge i x y := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨hi,hd⟩,hx⟩,hy⟩,hb⟩ := t
  obtain ⟨xr,xx,xz⟩ := Boundary.agreement hx
  obtain ⟨yl,yx,yz⟩ := Boundary.agreement hy
  have dur : p.S = width i := by rw [Piece.S,width,hd]
  have pos : 0 < p.S := dur.symm ▸ width_pos hi
  intro a ha
  obtain ⟨r,c⟩ := Budget.Data.complete u hb (close ha i) pos
  rw [cap_eq,quota_eq] at c
  refine ⟨⟨Piece.path r,p.adjust (Time.read b.frame.r),p.adjust (Time.read b.frame.z),
    p.record e (error i:ℝ)⟩,dur,c,?_,?_,?_,?_,?_,?_⟩
  · change (Piece.path r).f 0 = _
    rw [Piece.right]
    funext t
    simp only [Boundary.angle,xr,zero_mul,sub_zero]
  · change (Piece.path r).f (Piece.path r).S = _
    rw [Piece.left]
    funext t
    simp only [Boundary.angle,yl]
  · change p.adjust (Time.read b.frame.r) 0 = _
    rw [Piece.adjust,zero_div,Time.read,Time.zero_eval,xx]
  · change p.adjust (Time.read b.frame.z) 0 = _
    rw [Piece.adjust,zero_div,Time.read,Time.zero_eval,xz]
  · change p.adjust (Time.read b.frame.r) p.S = _
    rw [Piece.adjust,div_self pos.ne',Time.read,Time.one_eval,yx]
  · change p.adjust (Time.read b.frame.z) p.S = _
    rw [Piece.adjust,div_self pos.ne',Time.read,Time.one_eval,yz]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.edge
