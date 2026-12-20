import SolitonClassification.Gap.MomentOscillation

/-! # Global extrema of the corrected stress and their stationary equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


theorem Wc : Continuous s.W := continuous_iff_continuousAt.mpr fun t => (s.W_d t).continuousAt

theorem bottom_ex : ∃ t, ∀ u, s.W t ≤ s.W u := by
  obtain ⟨t,h⟩ := Pitch.peak s.Wc.neg (fun x => congrArg Neg.neg (s.W_period x)) s.lp
  exact ⟨t,fun u => neg_le_neg_iff.mp (h u)⟩

theorem top_ex : ∃ t, ∀ u, s.W u ≤ s.W t := Pitch.peak s.Wc s.W_period s.lp

def bottom := s.bottom_ex.choose
def top := s.top_ex.choose
theorem bottom_le (u : ℝ) : s.W s.bottom ≤ s.W u := s.bottom_ex.choose_spec u
theorem le_top (u : ℝ) : s.W u ≤ s.W s.top := s.top_ex.choose_spec u

theorem stationary_bottom : s.vw s.bottom=0 := by
  have h := (isMinOn_univ_iff.mpr s.bottom_le).isLocalMin univ_mem
  exact (mul_eq_zero.mp (h.hasDerivAt_eq_zero (s.W_d _))).resolve_left (s.sp _).ne'

theorem stationary_top : s.vw s.top=0 := by
  have h := (isMaxOn_univ_iff.mpr s.le_top).isLocalMax univ_mem
  exact (mul_eq_zero.mp (h.hasDerivAt_eq_zero (s.W_d _))).resolve_left (s.sp _).ne'

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.stationary_bottom
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.stationary_top
