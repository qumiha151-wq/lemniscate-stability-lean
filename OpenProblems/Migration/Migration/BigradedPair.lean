import Migration.BigradedIndex

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def Enc (W d : ℕ) (X Y : ℂ) (p : Pair) (z : ℂ) : Prop :=
  ∃ a b : ℂ, Reads W d X Y p.1.poly a ∧ Reads W d X Y p.2.poly b ∧ z = a+b*Complex.I

namespace Enc
variable {W d e : ℕ} {X Y z y : ℂ} {p q : Pair}

theorem mono (h : Enc W d X Y p z) (a : d ≤ e) : Enc W e X Y p z := by
  obtain ⟨b,c,h,g,t⟩ := h
  exact ⟨b,c,h.mono a,g.mono a,t⟩

theorem add (h : Enc W d X Y p z) (g : Enc W e X Y q y) :
    Enc W (max d e) X Y (pairAdd p q) (z+y) := by
  obtain ⟨a,b,l,r,rfl⟩ := h
  obtain ⟨c,f,u,v,rfl⟩ := g
  exact ⟨_,_,l.add u,r.add v,by ring⟩

theorem neg (h : Enc W d X Y p z) :
    Enc W d X Y (pairNeg p) (-z) := by
  obtain ⟨a,b,l,r,rfl⟩ := h
  exact ⟨_,_,l.neg,r.neg,by ring⟩

theorem mul (h : Enc W d X Y p z) (g : Enc W e X Y q y) :
    Enc W (d+e) X Y (pairMul p q) (z*y) := by
  obtain ⟨a,b,l,r,rfl⟩ := h
  obtain ⟨c,f,u,v,rfl⟩ := g
  refine ⟨_,_,((l.mul u).add (r.mul v).neg).mono (by simp),
    ((l.mul v).add (r.mul u)).mono (by simp),?_⟩
  linear_combination b*f*Complex.I_sq

theorem const (a b : ℤ) :
    Enc W 0 X Y (.scalar a,.scalar b) ((a:ℂ)+(b:ℂ)*Complex.I) :=
  ⟨_,_,Reads.scalar a,Reads.scalar b,rfl⟩

theorem scalar (a : ℤ) : Enc W 0 X Y (pairScalar a) (a:ℂ) := by
  simpa only [pairScalar,Int.cast_zero,zero_mul,add_zero] using
    (const (W:=W) (X:=X) (Y:=Y) a 0)

theorem scale (h : Enc W d X Y p z) (a : ℤ) :
    Enc W d X Y (pairScale a p) ((a:ℂ)*z) := by
  obtain ⟨b,c,l,r,rfl⟩ := h
  exact ⟨_,_,((Reads.scalar a).mul l).mono (by simp),
    ((Reads.scalar a).mul r).mono (by simp),by ring⟩

theorem shift (h : Enc W d X Y p z) (i j : ℕ) :
    Enc W (d+i) X Y (pairShift (i+W*j) p) (z*(X^i*Y^j)) := by
  obtain ⟨a,b,l,r,rfl⟩ := h
  exact ⟨_,_,l.mul (Reads.shift i j),r.mul (Reads.shift i j),by ring⟩

end Enc

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Enc.add
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Enc.mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Enc.scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Enc.shift
