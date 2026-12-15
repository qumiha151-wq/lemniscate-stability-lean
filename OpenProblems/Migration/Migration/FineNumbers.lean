import Migration.FineFactorial
import Migration.FineSymbol

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def den := scale (2^21) 127 * scale (2^256) 7
def expr := pairMul (tree 53 (encode data) (weight (2^21) 127) 7 0)
   (tree 1 adjust (weight (2^256) 7) 3 0)

def calcPair (w : ℕ) :=
    timesPair (fast w 53 (summaryPair w (encode data)) (weight (2^21) 127) 7 0)
      (fast w 1 (summaryPair w adjust) (weight (2^256) 7) 3 0)

theorem calc_eq (w : ℕ) : summaryPair w expr = calcPair w := by
  rw [expr,stats_mul,stats_tree,stats_tree,calcPair]

def test (w : ℕ) (p : StatsPair) : Bool :=
  decide (2*p.1.cap < 2^w) && decide (2*p.2.cap < 2^w) &&
    decide (((middleDigit w 6738 p.1.val).natAbs + (middleDigit w 6738 p.2.val).natAbs)*2^224 ≤ den)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked : test 6400 (calcPair 6400) = true := by decide +kernel

private theorem bound (p : Pair) (w : ℕ) (h : test w (summaryPair w p) = true) :
    ((p.1.poly.coeff 6738).natAbs + (p.2.poly.coeff 6738).natAbs)*2^224 ≤ den := by
  simp only [test,summaryPair,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [←recover w 6738 p.1 h.1.1,←recover w 6738 p.2 h.1.2]
  exact h.2

theorem coefficient :
    ((expr.1.poly.coeff 6738).natAbs + (expr.2.poly.coeff 6738).natAbs)*2^224 ≤ den := by
  exact bound expr 6400 (by rw [calc_eq]; exact checked)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.coefficient
