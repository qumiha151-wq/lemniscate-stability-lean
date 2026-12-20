import SolitonClassification.Limits.CompactSamples

/-! # The two real coefficients after removing a common error scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def riseRe (z : SampleSpace) : Wave :=
  (z.2.1.1*(2*z.1.1*z.2.2.1.1-2*z.1.2*z.2.2.1.2)) • (1:Wave)+
  z.2.1.2 • (z.2.2.1.1 • A+z.2.2.1.2 • B)+
  z.2.2.2 • (z.2.2.1.1 • realSource.correction.dx z.1.1 z.1.2+
    z.2.2.1.2 • realSource.correction.dy z.1.1 z.1.2)

def riseIm (z : SampleSpace) : Wave :=
  (z.2.1.1*(2*z.1.2*z.2.2.1.1+2*z.1.1*z.2.2.1.2)) • (1:Wave)+
  z.2.1.2 • (z.2.2.1.1 • C+z.2.2.1.2 • E)+
  z.2.2.2 • (z.2.2.1.1 • imagSource.correction.dx z.1.1 z.1.2+
    z.2.2.1.2 • imagSource.correction.dy z.1.1 z.1.2)

theorem riseRe_c : Continuous riseRe := by unfold riseRe Quad.dx Quad.dy;fun_prop
theorem riseIm_c : Continuous riseIm := by unfold riseIm Quad.dx Quad.dy;fun_prop

namespace Arc
variable (p : Arc)

def data (e a b t : ℝ) := inputs (p.x t) (p.y t) (p.w t) e a b (e^2/p.w t)

theorem factorRe (e a b t q : ℝ) :
    p.errorRe e (q*a) (q*b) t=q*atPhase (riseRe (p.data e a b t)) (p.θ t) := by
  simp only [errorRe,change,sample,riseRe,data,inputs,at_add,at_scale,
    show ∀ θ : ℝ, atPhase (1:Wave) θ=1 from fun _ => rfl]
  ring

theorem factorIm (e a b t q : ℝ) :
    p.errorIm e (q*a) (q*b) t=q*atPhase (riseIm (p.data e a b t)) (p.θ t) := by
  simp only [errorIm,change,sample,riseIm,data,inputs,at_add,at_scale,
    show ∀ θ : ℝ, atPhase (1:Wave) θ=1 from fun _ => rfl]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.riseRe_c
#print axioms ClosedSimilarity.Limits.Selected.riseIm_c
#print axioms ClosedSimilarity.Limits.Selected.Arc.factorRe
#print axioms ClosedSimilarity.Limits.Selected.Arc.factorIm
