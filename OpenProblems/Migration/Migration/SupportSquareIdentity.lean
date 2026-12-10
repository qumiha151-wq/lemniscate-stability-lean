import Migration.SupportPolynomial
import Migration.SupportHeightTable
import Migration.SupportSquareTable
import Migration.SupportSquareRes

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
open Certificate
namespace SquareIdentity
def heightTablePair : StatsPair := (heightTableRStats,heightTableIStats)
theorem heightTableEq : directPair 384 heightTable=heightTablePair := Prod.ext heightTableREq heightTableIEq
def squareTablePair : StatsPair := (squareTableRStats,squareTableIStats)
theorem squareTableEq : directPair 384 squareTable=squareTablePair := Prod.ext squareTableREq squareTableIEq
def squareResPair : StatsPair := (squareResRStats,squareResIStats)
theorem squareResEq : directPair 384 squareRes=squareResPair := Prod.ext squareResREq squareResIEq
def result : StatsPair := plusPair (plusPair (shiftPair 384 3584 (Stats.scalar (223*2^104),Stats.scalar 0)) (minusPair (scalePair 1000 (plusPair (scalePair (2^52) heightTablePair) (shiftPair 384 512 (timesPair squareTablePair squareTablePair)))))) (minusPair squareResPair)
theorem computed : summaryPair 384 squarePolynomial=result := by
  simp only [squarePolynomial,summaryPair_add,summaryPair_neg,summaryPair_mul,summaryPair_shift,summaryPair_scale,summaryPair_scalar,asPair_direct,heightTableEq,squareTableEq,squareResEq]
  rfl
private theorem cap1 : result.1.cap<2^384 := by decide +kernel
private theorem val1 : result.1.val=0 := by decide +kernel
private theorem cap2 : result.2.cap<2^384 := by decide +kernel
private theorem val2 : result.2.val=0 := by decide +kernel
theorem identity : squarePolynomial.1.poly=0 ∧ squarePolynomial.2.poly=0 :=
  vanish_of_summary _ _ computed cap1 cap2 val1 val2
end SquareIdentity
end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support.SquareIdentity.identity
