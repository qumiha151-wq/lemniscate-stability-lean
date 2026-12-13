import Migration.LabelFinal
import Migration.InitialMeanFast
import Migration.InitialMeanSignal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate ExactInitial.Packed
namespace Fejer


def turn (p : Pair) : Pair := (.neg p.2,p.1)

theorem turn_value (p : Pair) (x : ℝ) : pairValue (turn p) x = Complex.I * pairValue p x := by
  simp only [turn,pairValue,value_neg]
  linear_combination -p.2.value x * Complex.I_sq

def good (s : Stats) : Bool := decide (s.cap < 2^176 ∧ s.val = 0)

def passed (p : StatsPair) := good p.1 && good p.2

def valid (p : Pair) := passed (summaryPair 176 p)

theorem vanish {p : Pair} (ok : valid p = true) (x : ℝ) : pairValue p x = 0 := by
  simp only [valid,passed,good,summaryPair,Bool.and_eq_true,decide_eq_true_eq] at ok
  have f := zero_of_summary p.1 176 ok.1.1 ok.1.2
  have g := zero_of_summary p.2 176 ok.2.1 ok.2.2
  simp [pairValue,Expr.value,f,g]

def sub (a b : Pair) := pairAdd a (pairNeg b)
theorem sub_value (a b : Pair) (x : ℝ) :
    pairValue (sub a b) x = pairValue a x - pairValue b x := by
  rw [sub,value_pairAdd,value_pairNeg,sub_eq_add_neg]

def iStats (s : StatsPair) : StatsPair := (s.2.neg,s.1)
def diff (s t : StatsPair) := plusPair s (minusPair t)
def pack (t : Table) := directPair 176 t
def prime (t : Table) := directDeriv 176 64 t

theorem reduce_base (t : Table) : summaryPair 176 (asPair t) = pack t := by
  simp only [summaryPair,asPair,pack,directPair,project_summary]

theorem reduce_der (t : Table) : summaryPair 176 (angularDerivative 64 t) = prime t := by
  simp only [summaryPair,angularDerivative,prime,directDeriv,project_summary]

theorem reduce_sub (a b : Pair) :
    summaryPair 176 (sub a b) = diff (summaryPair 176 a) (summaryPair 176 b) := by
  simp only [summaryPair,sub,pairAdd,pairNeg,diff,plusPair,minusPair,summary_add,summary_neg]

theorem reduce_mul (a b : Pair) :
    summaryPair 176 (pairMul a b) = timesPair (summaryPair 176 a) (summaryPair 176 b) := by
  simp only [summaryPair,pairMul,timesPair,summary_add,summary_mul,summary_neg]

theorem reduce_shift (a : Pair) (n : ℕ) :
    summaryPair 176 (pairShift n a) = shiftPair 176 n (summaryPair 176 a) := by
  simp only [summaryPair,pairShift,shiftPair,summary_shift]

theorem reduce_turn (a : Pair) : summaryPair 176 (turn a) = iStats (summaryPair 176 a) := by
  simp only [summaryPair,turn,iStats,summary_neg]

theorem reduce_scale (a : Pair) (n : ℤ) :
    summaryPair 176 (pairScale n a) = scalePair n (summaryPair 176 a) := by
  simp only [summaryPair,pairScale,scalePair,summary_mul,summary_scalar]

end Fejer

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.turn_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.vanish
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_base
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_der
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_sub
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_shift
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_turn
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.reduce_scale
