import Migration.ProductTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/- Fusing the syntactic operations with their evaluations avoids
constructing all scalar subexpressions of the products. -/
variable (w : ℕ)

theorem add (a b : Pair) :
    summaryPair w (pairAdd a b) = plusPair (summaryPair w a) (summaryPair w b) := rfl

theorem neg (a : Pair) : summaryPair w (pairNeg a) = minusPair (summaryPair w a) := rfl

theorem scale (k : ℤ) (a : Pair) :
    summaryPair w (pairScale k a) = scalePair k (summaryPair w a) := rfl

theorem shift (k : ℕ) (a : Pair) :
    summaryPair w (pairShift k a) = shiftPair w k (summaryPair w a) := rfl

theorem mul (a b : Pair) :
    summaryPair w (pairMul a b) = timesPair (summaryPair w a) (summaryPair w b) := rfl

def val (k : ℤ) : StatsPair := (.scalar k,.scalar 0)

theorem scalar (k : ℤ) : summaryPair w (pairScalar k) = val k := rfl

theorem plus_comm (a b : StatsPair) : plusPair a b = plusPair b a := by
  simp only [plusPair,Stats.add,max_comm,add_comm]

def sum : {n : ℕ} → (Fin n → StatsPair) → StatsPair
  | 0,_ => val 0
  | _+1,f => plusPair (sum (fun i => f i.succ)) (f 0)

theorem sum_eq {n : ℕ} (f : Fin n → Pair) :
    summaryPair w (gather f) = sum (fun i => summaryPair w (f i)) := by
  induction n with
  | zero => rfl
  | succ n h => rw [gather,add,h,sum,plus_comm]

def mirror (n : ℕ) : Table → StatsPair
  | .entry r i => shiftPair w n (.scalar r,.scalar (-i))
  | .join j a b => plusPair (mirror n a) (mirror (n-j) b)

theorem mirror_eq (n : ℕ) (t : Table) : summaryPair w (SpectralCap.flip n t) = mirror w n t := by
  induction t generalizing n with
  | entry => rfl
  | join j a b ha hb => rw [SpectralCap.flip,add,ha,hb,mirror]

def row (n a : ℕ) (b : Table) :=
  let t := half b
  plusPair (shiftPair w (n+a) (directPair w t)) (mirror w n t)

theorem direct (t : Table) : summaryPair w (asPair t) = directPair w t := by
  simp only [summaryPair,asPair,directPair,project_summary]

theorem row_eq (n a : ℕ) (b : Table) : summaryPair w (realCode n a b) = row w n a b := by
  rw [realCode,add,shift,direct,mirror_eq,row]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.sum_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.row_eq
