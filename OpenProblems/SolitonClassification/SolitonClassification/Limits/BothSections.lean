import SolitonClassification.Limits.PotentialTransport

/-! # An integral half-turn verifies the two test conditions exactly -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)
variable {d : ℝ} (b : p.SectionAt d)
include b

variable {u : ℝ} {k : ℕ} (v : p.Runs g u k) (j : HalfReturn p u)
include v j

omit b in
theorem function_period (q d : ℝ) :
    Function.Periodic (functionAt g q d) (span p.slow.rate k) := by
  intro t
  have h : atTime g d (t+span p.slow.rate k)=atTime g d t+u := by
    rw [atTime,add_right_comm]
    exact v.translate _
  rw [functionAt,functionAt,h,potential_period g v.lap j q _]

theorem test (q : ℝ) :
    Response.Test q p.slow.rate (span p.slow.rate k) p.perturbation (shiftState g d) := by
  refine ⟨data_c g b,reading_c g b q,?_⟩
  have c : Continuous (fun t => Averaging.value (flux q (observedAt g d t)) (p.slow.rate*t)) :=
    (reading_c g b q).eval ((AddCircle.continuous_mk' cycle).comp
      (continuous_const.mul continuous_id'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => transport g b q t)
    (c.intervalIntegrable 0 (span p.slow.rate k))
  have e := function_period g v j q d 0
  rw [zero_add] at e
  rw [e,sub_self] at h
  exact h

omit b in
theorem both (q : ℝ) :
    Response.Test q p.slow.rate (span p.slow.rate k) p.perturbation (path p g) ∧
    Response.Test q p.slow.rate (span p.slow.rate k) p.perturbation
      (advance p.slow.rate (path p g)) := by
  have e : shiftState g 0=path p g := by funext x;rw [shiftState,add_zero]
  exact ⟨e ▸ test g p.section_zero v j q,test g p.section_tick v j q⟩

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.function_period
#print axioms ClosedSimilarity.Limits.Profile.test
#print axioms ClosedSimilarity.Limits.Profile.both
