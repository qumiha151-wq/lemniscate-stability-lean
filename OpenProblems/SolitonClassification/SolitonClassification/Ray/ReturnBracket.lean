import SolitonClassification.Ray.PhaseLimit

/-! # Keeping the endpoint on either side of the return to the centre -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def center := 1/γ
def leftTime := 1/(2*γ)
def rightTime := 3/(2*γ)

theorem left_pos : 0 < leftTime := by unfold leftTime; have := γ_pos; positivity
theorem left_center : leftTime < center := by
  have p := γ_pos
  unfold leftTime center
  field_simp
  norm_num

theorem center_right : center < rightTime := by
  have p := γ_pos
  unfold center rightTime
  field_simp
  norm_num

theorem right_end : rightTime < endTime := by
  have p := γ_pos
  unfold endTime rightTime
  field_simp
  norm_num

theorem left_right : leftTime < rightTime := left_center.trans center_right

theorem left_value : 1 - γ*leftTime = 1/2 := by
  have p := γ_pos
  unfold leftTime
  field_simp
  ring

theorem right_value : 1 - γ*rightTime = -(1/2) := by
  have p := γ_pos
  unfold rightTime
  field_simp
  ring

namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem east : 1/2 ≤ (unitDir z.β).re := by
  have a := unit_dist z.β 0
  rw [show unitDir 0 = 1 from spin_zero,sub_zero] at a
  have b := (Complex.abs_re_le_norm _).trans (a.trans z.beta_bound)
  rw [Complex.sub_re,Complex.one_re] at b
  linarith only [z.passage.mark.size,(abs_le.mp b).1]

theorem position_faces (L q c : ℝ) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R →
      0 < (x.motion.Y leftTime).re ∧ (x.motion.Y rightTime).re < 0 := by
  obtain ⟨H,e⟩ := return_limit L q c (by norm_num : (0:ℝ)<1/4)
  refine ⟨H,?_⟩
  intro x h
  have a := (Complex.abs_re_le_norm _).trans_lt (e x h leftTime
    ⟨left_pos.le,(left_right.trans right_end).le⟩).1
  have b := (Complex.abs_re_le_norm _).trans_lt (e x h rightTime
    ⟨(left_pos.trans left_right).le,right_end.le⟩).1
  rw [Complex.sub_re,Complex.re_ofReal_mul,left_value] at a
  rw [Complex.sub_re,Complex.re_ofReal_mul,right_value] at b
  constructor <;> linarith only [(abs_lt.mp a).1,(abs_lt.mp b).2,x.east]

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.position_faces
