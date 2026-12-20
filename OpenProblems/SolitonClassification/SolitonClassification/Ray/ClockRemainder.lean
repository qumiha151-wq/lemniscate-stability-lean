import SolitonClassification.Ray.PhaseParameters

/-! # A uniform clock remainder through the turning layer -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem clock_estimate {b t : ℝ} (u : z.Clear b) (i : t ∈ Icc 0 b) :
    |z.motion.clock t/z.R^6 - √(2*z.motion.w t)/2| ≤ (2+b)/(2*threshold q)/z.R^2 := by
  have j := u t i
  have a := z.floor_pos.trans j
  have r := z.pos
  have l := z.origin.force_bound t
  rw [abs_of_nonneg i.1] at l
  have f : |z.motion.m t*z.motion.F t| ≤ 2+b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (z.motion.m_bound a)).trans (by linarith [i.2])
  have h : 0 < threshold q := z.passage.width.pos.trans_le z.passage.width.bound
  have v : z.motion.h = z.R^6 := rfl
  rw [Motion.clock,v,sub_div,
    show z.R^6*z.motion.r t/2/z.R^6 = √(2*z.motion.w t)/2 by unfold Motion.r; field_simp,
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_div,abs_of_pos (by positivity : 0 < z.R^6),
    abs_of_pos (by positivity : 0 < 2*z.motion.w t)]
  apply le_trans (div_le_div_of_nonneg_right
    (div_le_div₀ ((abs_nonneg _).trans f) f (by positivity : 0 < 2*threshold q/z.R^4)
      (show 2*threshold q/z.R^4 ≤ 2*z.motion.w t by
        unfold floor at j
        rw [mul_div_assoc]
        linarith only [j])) (by positivity))
  exact le_of_eq (by field_simp)
end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.clock_estimate
