import SolitonClassification.Limits.SpinningBasis

/-! # The tangent relative to the stress axis has a real periodic angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def relative (t : ℝ) : ℂ := (M (t+crest):ℂ)^2-(V (t+crest):ℂ)*Complex.I
def waveAngle (t : ℝ) := -arcsin (V (t+crest))

theorem waveAngle_c : Continuous waveAngle :=
  (continuous_arcsin.comp (V_c.comp (continuous_id.add_const _))).neg

theorem waveAngle_p : Function.Periodic waveAngle cycle := by
  intro t
  rw [waveAngle,add_right_comm,V_p _];rfl

theorem relative_eq (t : ℝ) : relative t=spin (waveAngle t) := by
  have e := oval (t+crest)
  have k : V (t+crest)^2≤1 := by nlinarith [sq_nonneg (M (t+crest)^2)]
  have d : -1≤V (t+crest) := by nlinarith
  have f : V (t+crest)≤1 := by nlinarith
  have g : cos (arcsin (V (t+crest)))=M (t+crest)^2 := by
    rw [cos_arcsin,show 1-V (t+crest)^2=(M (t+crest)^2)^2 by linarith,
      Real.sqrt_sq (sq_nonneg _)]
  rw [spin_eq,waveAngle,cos_neg,sin_neg,g,sin_arcsin d f,relative]
  push_cast
  ring

theorem relative_d (t : ℝ) :
    HasDerivAt relative (2*(M (t+crest):ℂ)*Complex.I*relative t) t := by
  have i := (hasDerivAt_id' t).add_const crest
  apply ((((M_d _).comp t i).ofReal_comp.pow 2).sub
    (((V_d _).comp t i).ofReal_comp.mul_const Complex.I)).congr_deriv
  simp only [relative,Function.comp_apply,mul_one]
  push_cast
  linear_combination 2*(M (t+crest):ℂ)*(V (t+crest):ℂ)*Complex.I_sq

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.relative_eq
#print axioms ClosedSimilarity.Limits.Branch.relative_d
