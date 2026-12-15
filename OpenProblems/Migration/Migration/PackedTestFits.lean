import Migration.PackedTestProducts

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def all {r : ℕ} (f : Fin r → Bool) := (List.ofFn f).all id

theorem all_iff {r : ℕ} (f : Fin r → Bool) : all f = true ↔ ∀ i, f i = true := by
  simp [all,List.all_eq_true,List.mem_ofFn]

def fits (n : ℕ) (t : Table) := oddOffsets t && decide (extent (half t) ≤ n)
def arcFits (n m : ℕ) (a : Arc) :=
  decide (a.tail.length+1 ≤ m) && fits n a.l && fits n a.r &&
    all (fun i => fits n (a.tail.get i))

theorem arc_room {n m : ℕ} {a : Arc} (h : arcFits n m a = true) : Room a n m := by
  simp only [arcFits,fits,Bool.and_eq_true,decide_eq_true_eq,all_iff] at h
  exact ⟨⟨h.1.1.2.1,h.1.2.1,fun i => (h.2 i).1⟩,h.1.1.1,h.1.1.2.2,h.1.2.2,fun i => (h.2 i).2⟩

variable {n m : ℕ}

def fieldFits (n : ℕ) (a : FieldRows m) := all (fun i => fits (n+1) (a i))

theorem field_room {a : FieldRows m} (h : fieldFits n a = true) : Fits a n := by
  simp only [fieldFits,fits,all_iff,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

def space (u : Piece n m) :=
  arcFits n m u.a && fieldFits n u.b && fieldFits n u.p &&
    all (fun i => decide ((Support.moment true 0 (u.p i)).1 = 0))

theorem fits_all {u : Piece n m} (h : space u = true) : u.FitsAll := by
  simp only [space,Bool.and_eq_true,all_iff,decide_eq_true_eq] at h
  exact ⟨arc_room h.1.1.1,field_room h.1.1.2,field_room h.1.2,h.2⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.all_iff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.fits_all
