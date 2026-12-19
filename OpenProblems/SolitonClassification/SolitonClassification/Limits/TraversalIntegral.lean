import SolitonClassification.Limits.CompleteSpans

/-! # An unordered sum of exact integrals over all complete traversals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem passage_integrals (p : W s=0) (q : W t=0) {f : ℝ → ℝ} (j : Continuous f) :
    HasSum (fun c : marks Y W s t =>
      ∫ x in leftEnd W c..rightEnd W c, f x)
      (∫ x in Ioc s t ∩ crossingTimes W, f x) := by
  let : Countable (marks Y W s t) := (a.marks_countable s t).to_subtype
  have k : IntegrableOn f (⋃ c : marks Y W s t, spanAt W c) := by
    rw [←a.crossing_union p q]
    exact j.integrableOn_Ioc.mono_set inter_subset_left
  rw [a.crossing_union p q]
  apply (hasSum_integral_iUnion
    (s:=fun c : marks Y W s t => spanAt W c)
    (fun c => (a.span_open c).measurableSet) (a.spans_disjoint s t) k).congr_fun
  intro c
  have h := inside c.2.2
  rw [intervalIntegral.integral_of_le (h.1.trans h.2).le,(a.passage c.2.2).1,
    integral_Ioc_eq_integral_Ioo]

theorem passage_sum (l : s≤t) (p : W s=0) (q : W t=0)
    {f : ℝ → ℝ} (j : Continuous f) (h : ∀ x, W x=0 → f x=0) :
    HasSum (fun c : marks Y W s t =>
      ∫ x in leftEnd W c..rightEnd W c, f x) (∫ x in s..t, f x) := by
  have g : ∫ x in Ioc s t, f x = ∫ x in Ioc s t ∩ crossingTimes W, f x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc inter_subset_left
    intro x i
    exact h x (by_contra fun z => i.2 ⟨i.1,z⟩)
  rw [intervalIntegral.integral_of_le l,g]
  exact a.passage_integrals p q j

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.passage_integrals
#print axioms ClosedSimilarity.Limits.Chain.passage_sum
