import Migration.CompactTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Compact

def attach (p q : StatsPair) : StatsPair :=
  (⟨p.1.deg,p.1.cap,q.1.val⟩,⟨p.2.deg,p.2.cap,q.2.val⟩)

def erase (p : StatsPair) := attach p (Fast.val 0)

/-- Three independently translated sums. The middle one remains close
to frequency zero. -/
structure Pieces where
  bounds : StatsPair
  high : Aligned
  low : Aligned
  mid : Aligned

namespace Pieces

def value (w : ℕ) (p : Pieces) :=
  attach p.bounds (plusPair (plusPair (p.high.read w) (p.low.read w)) (p.mid.read w))

def merge (w : ℕ) (p q : Pieces) : Pieces :=
  ⟨plusPair p.bounds q.bounds,Aligned.add w p.high q.high,Aligned.add w p.low q.low,
    Aligned.add w p.mid q.mid⟩

theorem merge_value (w : ℕ) (p q : Pieces) :
    value w (merge w p q) = plusPair (value w p) (value w q) := by
  simp only [value,merge,Aligned.eval,attach,plusPair,Stats.add]
  congr 2 <;> ring

def nil : Pieces := ⟨Fast.val 0,⟨0,Fast.val 0⟩,⟨0,Fast.val 0⟩,⟨0,Fast.val 0⟩⟩

theorem nil_value (w : ℕ) : value w nil = Fast.val 0 := by
  simp [value,nil,Fast.val,Aligned.read,shiftPair,Stats.shift,Stats.scalar,
    Int.shiftLeft_eq,attach,plusPair,Stats.add]

def wave (W m j : ℕ) (p : StatsPair) : Pieces :=
  ⟨Fast.wave 0 W m j (erase p),⟨W*(m+j),p⟩,⟨W*(m-j),p⟩,⟨0,Fast.val 0⟩⟩

theorem wave_value (w W m j : ℕ) (p : StatsPair) :
    value w (wave W m j p) = Fast.wave w W m j p := by
  simp [value,wave,Fast.wave,Fast.delay,Aligned.read,attach,erase,shiftPair,plusPair,
    Stats.add,Stats.shift,Fast.val,Stats.scalar,Int.shiftLeft_eq]

def extra (w W m j : ℕ) (p : StatsPair) : Pieces :=
  let a := scalePair 4 p
  let b := minusPair a
  ⟨Fast.extra 0 W m j (erase p),⟨W*(m+(j+2)),a⟩,⟨W*(m-(j+2)),a⟩,
    Aligned.add w ⟨W*(m+affine j),b⟩ ⟨W*(m-affine j),b⟩⟩

theorem extra_value (w W m j : ℕ) (p : StatsPair) :
    value w (extra w W m j p) = Fast.extra w W m j p := by
  simp only [value,extra,Aligned.eval]
  simp only [Aligned.read,Fast.extra,Fast.wave,Fast.delay,
    attach,erase,shiftPair,plusPair,minusPair,scalePair,Stats.add,Stats.mul,
    Stats.scalar,Stats.shift,Stats.neg,Int.shiftLeft_eq]
  congr 2 <;> ring

end Pieces

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Pieces.merge_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Pieces.nil_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Pieces.wave_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Pieces.extra_value
