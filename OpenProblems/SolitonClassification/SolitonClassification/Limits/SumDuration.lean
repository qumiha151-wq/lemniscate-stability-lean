import SolitonClassification.Limits.TraversalIntegral

/-! # Exact length between two cuts as a sum over all centers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem duration_series (p : W s=0) (q : W t=0) :
    HasSum (fun c : marks Y W s t => 2*halfTime*radius W c)
      (volume.real (Ioc s t ∩ crossingTimes W)) := by
  have j := a.passage_integrals p q (f:=fun _ => (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at j
  apply j.congr_fun
  intro c
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,leftEnd,rightEnd,halfSpan,halfTime]
  ring

theorem sum_length (l : s≤t) (p : W s=0) (q : W t=0) :
    Summable (fun c : marks Y W s t => radius W c) ∧
    t-s = volume.real (Ioc s t ∩ residual Y W) +
      2*halfTime*(∑' c : marks Y W s t, radius W c) +
      variationOnFromTo (reach Y W) univ s t := by
  have h := a.duration_series p q
  refine ⟨(summable_mul_left_iff (by have := half_pos;positivity : 2*halfTime≠0)).mp
    h.summable,?_⟩
  rw [a.time_split l,←h.tsum_eq,tsum_mul_left]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.duration_series
#print axioms ClosedSimilarity.Limits.Chain.sum_length
