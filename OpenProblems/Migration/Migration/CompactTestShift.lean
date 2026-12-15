import Migration.BandTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem delay_add (w a b : ℕ) (p : StatsPair) :
    shiftPair w a (shiftPair w b p) = shiftPair w (b+a) p := by
  simp only [shiftPair,Stats.shift,Int.shiftLeft_eq,mul_assoc,←pow_add,mul_add,add_assoc]

theorem delay_commute (w a : ℕ) (p q : StatsPair) :
    shiftPair w a (plusPair p q) = plusPair (shiftPair w a p) (shiftPair w a q) := by
  simp only [shiftPair,plusPair,Stats.shift,Stats.add,Int.shiftLeft_eq,add_mul,max_add_add_right]

/-- A common shift can be left unevaluated until two terms are added. -/
structure Aligned where
  offset : ℕ
  pair : StatsPair

def Aligned.read (w : ℕ) (a : Aligned) := shiftPair w a.offset a.pair

def Aligned.add (w : ℕ) (a b : Aligned) : Aligned :=
  let d := min a.offset b.offset
  ⟨d,plusPair (shiftPair w (a.offset-d) a.pair) (shiftPair w (b.offset-d) b.pair)⟩

theorem Aligned.eval (w : ℕ) (a b : Aligned) :
    read w (add w a b) = plusPair (read w a) (read w b) := by
  simp only [read,add,delay_commute,delay_add,Nat.sub_add_cancel (min_le_left _ _),
    Nat.sub_add_cancel (min_le_right _ _)]

def reverse (w n : ℕ) : Table → Aligned
  | .entry r i => ⟨n,.scalar r,.scalar (-i)⟩
  | .join j a b => Aligned.add w (reverse w n a) (reverse w (n-j) b)

theorem reverse_eq (w n : ℕ) (a : Table) : Aligned.read w (reverse w n a) = Fast.mirror w n a := by
  induction a generalizing n with
  | entry => rfl
  | join j a b l r => rw [reverse,Aligned.eval,l,r,Fast.mirror]

def row (w n a : ℕ) (b : Table) :=
  let t := half b
  plusPair (shiftPair w (n+a) (directPair w t)) (Aligned.read w (reverse w n t))

theorem row_eq (w n a : ℕ) (b : Table) : row w n a b = Fast.row w n a b := by
  simp only [row,reverse_eq,Fast.row]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.delay_add
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.delay_commute
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.reverse_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.row_eq
