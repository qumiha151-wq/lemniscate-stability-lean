import SolitonClassification.Gap.CorrectedPeaks

/-! # Relative control of both endpoints of the corrected stress range -/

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


theorem bracket (t : ℝ) :
    (1-s.cap)*s.rad t^2 ≤ s.W t ∧ s.W t ≤ (1+s.cap)*s.rad t^2 := by
  rw [s.eq]
  have h := abs_le.mp ((s.w_error t).trans (mul_le_mul_of_nonneg_left (s.err_le t) (s.wp t).le))
  constructor <;> linarith only [h.1,h.2]

theorem top_control : |s.W s.top-1| ≤ s.cap := by
  obtain ⟨t,_,i⟩ := s.extreme.2
  have h := (s.bracket t).1.trans (s.le_top _)
  rw [i,one_pow,mul_one] at h
  have k := (s.bracket s.top).2.trans
    (mul_le_of_le_one_right (add_pos one_pos s.cap_pos).le
      (pow_le_one₀ (s.rp _).le (s.high _)))
  exact abs_le.mpr (by constructor <;> linarith only [h,k])

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c


theorem bottom_control : |s.W s.bottom/s.ν^2-1|≤s.cap := by
  obtain ⟨t,_,e⟩ := s.extreme.1
  have q := (s.bottom_le t).trans (s.bracket t).2
  rw [e] at q
  have v : 0≤1-s.cap := by linarith only [c.tiny]
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.νp.le (s.low _) 2) v).trans
    (s.bracket s.bottom).1
  have a := (le_div_iff₀ (sq_pos_of_pos s.νp)).mpr h
  have b := (div_le_iff₀ (sq_pos_of_pos s.νp)).mpr q
  exact abs_le.mpr (by constructor <;> linarith only [a,b])

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.top_control
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.bottom_control
