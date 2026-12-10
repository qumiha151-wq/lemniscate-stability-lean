import Migration.InitialMeanSourceStats
import Migration.InitialMeanTrialReal
import Migration.InitialMeanTrialImag
import Migration.InitialMeanTrialDReal
import Migration.InitialMeanTrialDImag
import Migration.InitialMeanResidualReal
import Migration.InitialMeanResidualImag

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate

def exactEquation := equation 10000 155 trial residual
def arithmetic := combine 384 10000 155 (sourceReStats,sourceImStats)
  (trialRealStats,trialImagStats) (trialDRealStats,trialDImagStats) (residualRealStats,residualImagStats)

theorem exact_summary : summaryPair 384 exactEquation=arithmetic := by
  rw [exactEquation,direct_summary]
  unfold summaryPair directPair directDeriv arithmetic
  rw [sourceReEq,sourceImEq]
  change combine 384 10000 155 (sourceReStats,sourceImStats)
    (trial.direct 384 realAt 0,trial.direct 384 imagAt 0)
    (trial.direct 384 dRealAt (-10000),trial.direct 384 dImagAt (-10000))
    (residual.direct 384 realAt 0,residual.direct 384 imagAt 0)=_
  rw [trialRealEq,trialImagEq,trialDRealEq,trialDImagEq,residualRealEq,residualImagEq]

private theorem real_cap : arithmetic.1.cap<2^384 := by decide +kernel
private theorem imag_cap : arithmetic.2.cap<2^384 := by decide +kernel
private theorem real_zero : arithmetic.1.val=0 := by decide +kernel
private theorem imag_zero : arithmetic.2.val=0 := by decide +kernel

theorem identity_real : exactEquation.1.poly=0 := by
  have eq : summary 384 exactEquation.1=arithmetic.1 := congrArg Prod.fst exact_summary
  exact zero_of_summary _ 384 (by rw [eq];exact real_cap) (by rw [eq];exact real_zero)

theorem identity_imag : exactEquation.2.poly=0 := by
  have eq : summary 384 exactEquation.2=arithmetic.2 := congrArg Prod.snd exact_summary
  exact zero_of_summary _ 384 (by rw [eq];exact imag_cap) (by rw [eq];exact imag_zero)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate.identity_real
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate.identity_imag
