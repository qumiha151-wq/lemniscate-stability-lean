import SolitonClassification.Limits.PositiveClock
import SolitonClassification.Limits.StressWindow

/-! # A phase coordinate with unit limiting speed at the circular orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def crest := BernoulliGeometry.arc (π/2)

theorem crest_data : M crest=1 ∧ V crest=0 := by
  simp [M,V,crest,BernoulliGeometry.angle_arc,BernoulliGeometry.height,
    BernoulliGeometry.root,BernoulliGeometry.slope]

namespace Motion
variable (z : Motion)

def rate := z.h/√2
def phaseAt (x : ℝ) := z.rate*x+crest
def step := cycle/z.rate
def speed (t : ℝ) := z.clock t/z.rate

theorem rate_pos : 0<z.rate := div_pos z.hp (by positivity)
theorem step_pos : 0<z.step := div_pos cycle_pos z.rate_pos
theorem step_eq (x : ℝ) : z.phaseAt (x+z.step)=z.phaseAt x+cycle := by
  rw [phaseAt,phaseAt,mul_add,step,mul_div_cancel₀ _ z.rate_pos.ne'];ring

theorem speed_eq (t : ℝ) :
    z.speed t=√(z.w t)-(1/(2*z.rate))*z.m t*z.F t/z.w t := by
  have j := z.hp
  rw [speed,clock,sub_div,r,Real.sqrt_mul (by norm_num)]
  congr 1
  · rw [rate];field_simp;rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];ring
  ring

theorem speed_error {t : ℝ} (m : 0<z.w t) :
    |z.speed t-√(z.w t)|≤ |z.F t|/(2*z.w t)/z.rate := by
  have i := z.rate_pos
  rw [z.speed_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_mul,
    abs_mul,abs_of_pos m,abs_of_pos (by positivity : 0<1/(2*z.rate))]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (z.m_bound m) (by positivity : 0≤1/(2*z.rate)))
    (abs_nonneg _)) m.le)
  exact le_of_eq (by field_simp)

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.speed_error
