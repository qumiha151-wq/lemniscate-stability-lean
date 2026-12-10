import Migration.SupportPolynomial
import Migration.SupportTanTable
import Migration.SupportTanRes

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
open Certificate
namespace TanIdentity
def tanTablePair : StatsPair := (tanTableRStats,tanTableIStats)
theorem tanTableEq : directPair 384 tanTable=tanTablePair := Prod.ext tanTableREq tanTableIEq
def tanResPair : StatsPair := (tanResRStats,tanResIStats)
theorem tanResEq : directPair 384 tanRes=tanResPair := Prod.ext tanResREq tanResIEq
def tanTableDeriv : StatsPair := (tanTableDRStats,tanTableDIStats)
theorem tanTableDeq : directDeriv 384 3584 tanTable=tanTableDeriv := Prod.ext tanTableDREq tanTableDIEq
private theorem sourceEq : summaryPair 384 (angleSymbol referenceModes)=(sourceReStats,sourceImStats) := Prod.ext sourceReEq sourceImEq
def result : StatsPair := plusPair (plusPair (shiftPair 384 500 (scalePair (2^115) tanTableDeriv)) (minusPair (timesPair (sourceReStats,sourceImStats) tanTablePair))) (minusPair tanResPair)
theorem computed : summaryPair 384 tanPolynomial=result := by
  simp only [tanPolynomial,summaryPair_add,summaryPair_neg,summaryPair_mul,summaryPair_shift,summaryPair_scale,asPair_direct,angular_direct,sourceEq,tanTableEq,tanResEq,tanTableDeq]
  rfl
private theorem cap1 : result.1.cap<2^384 := by decide +kernel
private theorem val1 : result.1.val=0 := by decide +kernel
private theorem cap2 : result.2.cap<2^384 := by decide +kernel
private theorem val2 : result.2.val=0 := by decide +kernel
theorem identity : tanPolynomial.1.poly=0 ∧ tanPolynomial.2.poly=0 :=
  vanish_of_summary _ _ computed cap1 cap2 val1 val2
end TanIdentity
end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support.TanIdentity.identity
