import SolitonClassification.Ray.DirectionGap

/-! # A lifted stress direction defined wherever the stress is positive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

def heading (t : ℝ) := z.x.θ (z.time t) + arcsin (z.motion.v t)

theorem spin_heading {t : ℝ} (p : 0 < z.motion.w t) :
    spin (z.heading t) = z.motion.e t := by
  rw [heading,spin_add,z.motion.argument p,mul_comm]
  rfl

theorem heading_c {K : Set ℝ} (h : ∀ t ∈ K, 0 < z.motion.w t) :
    ContinuousOn z.heading K := by
  have j : Continuous z.x.θ := continuous_iff_continuousAt.mpr
    (fun s => (z.x.turn s).continuousAt)
  exact (j.comp (show Continuous z.time by unfold time; fun_prop)).continuousOn.add
    (continuous_arcsin.comp_continuousOn (z.motion.J_c.continuousOn.div
      z.motion.w_c.continuousOn (fun t i => (h t i).ne')))

theorem e_eq (t : ℝ) :
    z.motion.e t = z.x.S (z.time t)/(‖z.x.S (z.time t)‖:ℂ) := by
  rw [Motion.e,Motion.w,z.motionW,Shot.force,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos z.pos]
  push_cast
  exact div_div_div_cancel_right₀ (pow_ne_zero 6 z.nc) _ _

theorem turn_pos {t : ℝ} (j : t ∈ Icc 0 (c/4)) : 0 < z.motion.w t := by
  rw [Motion.w,z.motionW,Shot.force,norm_div,norm_pow]
  exact div_pos (z.passage.phase_safe (z.passage.entry_time j))
    (pow_pos (norm_pos_iff.mpr z.nc) _)

theorem turn_gap {t : ℝ} (j : t ∈ Icc 0 (c/4)) :
    1/2 < ‖z.motion.e t - unitDir z.β‖ := by
  have i := z.passage.entry_time j
  have h := z.passage.strict i
  rw [z.x.negative,neg_pos] at h
  have b := z.passage.close i
  rw [← Complex.ofReal_pow] at b
  rw [z.e_eq]
  exact direction_gap (pow_pos z.pos 3) h b

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.spin_heading
#print axioms ClosedSimilarity.Limits.Ray.Run.turn_gap
