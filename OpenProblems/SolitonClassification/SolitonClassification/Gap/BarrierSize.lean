import SolitonClassification.Gap.AngularBarrier

/-! # The amplitude of the angular barrier is negligible compared with the stress radius. -/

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

def margin : ℝ := 3000*(|s.p.b|/s.ν)*(π/2)+320000*budget*ceiling*separation s.p

theorem margin_eq :
    s.ν*s.margin=3000*|s.p.b| *(π/2)+160000*(budget*s.ε/s.ν)*(2*ceiling/s.ν) := by
  have i := s.νp
  rw [margin,show separation s.p=s.ε/s.ν^3 from rfl]
  field_simp
  ring

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem guard_le (t : ℝ) : |s.guard t|≤s.ν*s.margin := by
  have h : |s.X t|≤2*ceiling/s.ν := by
    apply (c.x t).trans
    rw [le_div_iff₀ s.νp]
    linarith only [s.vh t]
  have i := abs_le.mpr ⟨(neg_pi_div_two_lt_arctan (s.X t)).le,(arctan_lt_pi_div_two _).le⟩
  rw [s.margin_eq,Support.guard]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (by positivity : 0≤(3000:ℝ)*|s.p.b|)]
    exact mul_le_mul_of_nonneg_left i (by positivity)
  · have e : 0<160000*(budget*s.ε/s.ν) := mul_pos (by norm_num) s.load_pos
    rw [abs_mul,abs_of_pos e]
    exact mul_le_mul_of_nonneg_left h e.le

end Calm

theorem margin_limit {s : ℕ → Support} (i : Intermediate (fun n => (s n).p)) :
    Tendsto (fun n => (s n).margin) atTop (𝓝 0) := by
  have u := ((i.pitch.const_mul 3000).mul_const (π/2)).add
    (i.scale.const_mul (320000*budget*ceiling))
  simpa only [Support.margin,Support.ν,zero_mul,mul_zero,add_zero] using! u

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.guard_le
#print axioms ClosedSimilarity.Limits.Selected.Gap.margin_limit
