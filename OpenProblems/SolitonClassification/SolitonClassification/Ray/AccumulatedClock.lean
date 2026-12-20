import SolitonClassification.Ray.SplitRate

/-! # Real phase and the integrated oscillator frequency agree up to a fourth power -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def startGap := |crest - BernoulliGeometry.arc (-(π/2))|
def clockCost (q : ℝ) := (2+rightTime)/(2*threshold q)

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem time_window : p.t ∈ Icc 0 rightTime :=
  ⟨left_pos.le.trans p.times.1,p.times.2⟩

include p in
theorem cost_pos : 0 < clockCost q := by
  have t := p.z.passage.width.pos.trans_le p.z.passage.width.bound
  have r := right_pos
  unfold clockCost
  positivity

def clockGap (s : ℝ) :=
  p.z.phase s - crest - p.z.R^6*((∫ t in (0:ℝ)..s, p.z.motion.r t)/2)

theorem clock_control :
    |p.clockGap p.t - p.clockGap 0| ≤ clockCost q*p.z.R^4*rightTime := by
  have r := p.z.pos
  have b := p.cost_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show p.t - 0 ≤ rightTime by
    linarith only [p.times.2]) (show 0 ≤ clockCost q*p.z.R^4 by positivity))
  apply travel p.time_window.1
  intro t i
  have d : t ∈ Icc 0 rightTime := ⟨i.1,i.2.trans p.times.2⟩
  have e := intervalIntegral.integral_hasDerivAt_right (p.z.motion.r_c.intervalIntegrable 0 t)
    (p.z.motion.r_c.stronglyMeasurableAtFilter _ _) (p.z.motion.r_c.continuousAt)
  refine ⟨_,((p.z.phase_d p.clear d).sub_const crest).sub
    ((e.div_const 2).const_mul (p.z.R^6)),?_⟩
  have u : |p.z.motion.clock t / p.z.R^6 - p.z.motion.r t/2| ≤ clockCost q/p.z.R^2 :=
    p.z.clock_estimate p.clear d
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ p.z.R^6 by positivity)
  have a := abs_of_pos (show 0 < p.z.R^6 by positivity)
  rw [show p.z.R^6*|p.z.motion.clock t / p.z.R^6 - p.z.motion.r t/2| =
    |p.z.R^6*(p.z.motion.clock t / p.z.R^6 - p.z.motion.r t/2)| by rw [abs_mul,a],
    mul_sub,mul_div_cancel₀ _ (by positivity : p.z.R^6 ≠ 0)] at v
  exact v.trans_eq (by field_simp)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.clock_control
