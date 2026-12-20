import SolitonClassification.Gap.ClosedStressGap

/-! # The nearest half turn and its continuous residual near the identity -/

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

def index (x : ℝ) : ℤ := round (x/π)
def offset (x : ℝ) := x-(index x:ℝ)*π
def spinSlope (x h : ℝ) := (spin (2*x)-1)/((h:ℂ)*x)

theorem double_offset (x : ℝ) : 2*offset x=2*x-index x*(2*π) := by rw [offset];ring

theorem offset_bound (x : ℝ) : |2*offset x|≤π := by
  have u : |x/π-(index x:ℝ)| * |π|≤1/2* |π| := by
    rw [abs_of_pos pi_pos]
    exact mul_le_mul_of_nonneg_right (abs_sub_round (x/π)) pi_pos.le
  rw [←abs_mul,sub_mul,div_mul_cancel₀ _ pi_pos.ne',abs_of_pos pi_pos] at u
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),offset]
  linarith only [u]

theorem read_offset (x : ℝ) : arccos (spin (2*x)).re=|2*offset x| := by
  have k := arccos_cos (abs_nonneg _) (offset_bound x)
  rw [cos_abs,double_offset,cos_sub_int_mul_two_pi] at k
  rw [spin_eq,Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    mul_zero,zero_mul,sub_zero,add_zero,Complex.ofReal_re,double_offset]
  exact k

theorem sinc_identity (x : ℝ) : x*sinc x=sin x := by
  by_cases e : x=0
  · simp [e]
  rw [sinc_of_ne_zero e,mul_div_cancel₀ _ e]

theorem read_sine (x : ℝ) :
    (spin (2*x)-1).im=2*offset x*sinc (2*offset x) := by
  rw [sinc_identity,double_offset,sin_sub_int_mul_two_pi]
  rw [spin_eq,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_im,Complex.I_im,Complex.one_im,zero_mul,mul_one,add_zero,zero_add,
    sub_zero,Complex.ofReal_re]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.read_offset
#print axioms ClosedSimilarity.Limits.Selected.Gap.read_sine
