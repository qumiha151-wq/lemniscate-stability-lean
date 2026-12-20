import SolitonClassification.Limits.ScaledForcing

/-! # A continuous real-linear mean on the algebra of complex phase profiles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def phaseMean : Signal →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (avg.comp (project Complex.reCLM))+
    Complex.I • Complex.ofRealCLM.comp (avg.comp (project Complex.imCLM))

theorem phaseMean_eq (f : Signal) : phaseMean f=mean f := by
  rw [mean,mul_comm _ Complex.I];rfl

theorem linear (x y : Signal) : mean (x+y)=mean x+mean y := by
  rw [←phaseMean_eq,map_add,phaseMean_eq,phaseMean_eq]

theorem pure_real (f : Wave) : mean (embed f)=(avg f:ℂ) := by
  simpa [Averaging.pair] using mean_pair f 0

theorem mult_cd : ContDiff ℝ ω mult := by
  change ContDiff ℝ ω (fun p : Input => Complex.ofRealCLM p.1.1.2.2*
    Complex.exp (Complex.ofRealCLM (2*p.1.2)*Complex.I))
  fun_prop

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.phaseMean_eq
#print axioms ClosedSimilarity.Limits.Selected.Response.linear
#print axioms ClosedSimilarity.Limits.Selected.Response.pure_real
#print axioms ClosedSimilarity.Limits.Selected.Response.mult_cd
