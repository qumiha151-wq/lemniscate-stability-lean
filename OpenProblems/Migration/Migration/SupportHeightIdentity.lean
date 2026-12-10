import Migration.SupportPolynomial
import Migration.SupportTanTable
import Migration.SupportConjTable
import Migration.SupportHeightRes
import Migration.SupportHeightTable

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
open Certificate
namespace HeightIdentity
def tanTablePair : StatsPair := (tanTableRStats,tanTableIStats)
theorem tanTableEq : directPair 384 tanTable=tanTablePair := Prod.ext tanTableREq tanTableIEq
def conjTablePair : StatsPair := (conjTableRStats,conjTableIStats)
theorem conjTableEq : directPair 384 conjTable=conjTablePair := Prod.ext conjTableREq conjTableIEq
def heightResPair : StatsPair := (heightResRStats,heightResIStats)
theorem heightResEq : directPair 384 heightRes=heightResPair := Prod.ext heightResREq heightResIEq
def heightTableDeriv : StatsPair := (heightTableDRStats,heightTableDIStats)
theorem heightTableDeq : directDeriv 384 3584 heightTable=heightTableDeriv := Prod.ext heightTableDREq heightTableDIEq
def result : StatsPair := plusPair (plusPair heightTableDeriv (timesPair (Stats.scalar 0,Stats.scalar 4) (plusPair tanTablePair (minusPair conjTablePair)))) (minusPair heightResPair)
private theorem fourI : summaryPair 384 (.scalar 0,.scalar 4)=(Stats.scalar 0,Stats.scalar 4) := rfl
theorem computed : summaryPair 384 heightPolynomial=result := by
  unfold result
  simp only [heightPolynomial,summaryPair_add,summaryPair_neg,summaryPair_mul,asPair_direct,angular_direct,
    fourI,tanTableEq,conjTableEq,heightResEq,heightTableDeq]
private theorem cap1 : result.1.cap<2^384 := by decide +kernel
private theorem val1 : result.1.val=0 := by decide +kernel
private theorem cap2 : result.2.cap<2^384 := by decide +kernel
private theorem val2 : result.2.val=0 := by decide +kernel
theorem identity : heightPolynomial.1.poly=0 ∧ heightPolynomial.2.poly=0 :=
  vanish_of_summary _ _ computed cap1 cap2 val1 val2
end HeightIdentity
end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support.HeightIdentity.identity
