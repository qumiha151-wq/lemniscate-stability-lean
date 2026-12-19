import SolitonClassification.Limits.ArcData

/-! # A global arclength coordinate, with an exact lift of one period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem clock_exists : ∃ f : ℝ ≃o ℝ, ∀ t, f t=r.arc t :=
  real_clock r.arc_d (mul_pos (mul_pos r.pos r.ep) (by norm_num)) r.floor

def clock := r.clock_exists.choose
def phaseAt := r.clock.symm

theorem clock_eq (t : ℝ) : r.clock t=r.arc t := r.clock_exists.choose_spec t

theorem phase_d (s : ℝ) : HasDerivAt r.phaseAt (r.speed (r.phaseAt s))⁻¹ s := by
  have d (t : ℝ) : HasDerivAt r.clock (r.speed t) t := by
    rw [show ⇑r.clock=r.arc from funext r.clock_eq]
    exact r.arc_d _
  exact HasDerivAt.of_local_left_inverse r.phaseAt.continuous.continuousAt (d _)
    (r.speed_pos _).ne' (Eventually.of_forall r.clock.apply_symm_apply)

theorem clock_zero : r.clock 0=0 := by simp [clock_eq,arc,cumulative]
theorem phase_zero : r.phaseAt 0=0 := r.clock.symm_apply_eq.mpr r.clock_zero.symm

theorem integral_shift (f : Wave) (t : ℝ) :
    cumulative (atPhase f) (t+cycle)=cumulative (atPhase f) t+cycle*avg f := by
  have a := centered_p f t
  rw [centered,centered,add_mul] at a
  linarith

theorem clock_step (t : ℝ) : r.clock (t+cycle)=r.clock t+r.length := by
  rw [r.clock_eq,r.clock_eq,arc,arc,lapse,integral_shift,length,duration]
  ring

theorem length_pos : 0<r.length := by
  have v := r.clock.strictMono (lt_add_of_pos_right (0:ℝ) cycle_pos)
  rwa [r.clock_step,lt_add_iff_pos_right] at v

theorem phase_step (s : ℝ) : r.phaseAt (s+r.length)=r.phaseAt s+cycle := by
  apply r.clock.injective
  rw [r.clock_step,phaseAt,r.clock.apply_symm_apply,r.clock.apply_symm_apply]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.phase_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.length_pos
#print axioms ClosedSimilarity.Limits.Branch.ArcData.phase_step
