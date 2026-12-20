import SolitonClassification.Ray.RunEquations

/-! # The entrance data at the slow scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Origin (z : Motion) : Prop where
  unit : z.D = 1
  point : ‖z.Y 0‖ ≤ 2
  stress : ‖z.W 0‖ ≤ 2

namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem baseY : ‖z.motion.Y 0 - unitDir z.β‖ ≤ trackCost L/z.R^3 := by
  have p := z.pos
  have g := z.passage.mark.tracking z.passage.large.twice z.passage.initial (z.R^3)
    (right_mem_Icc.mpr (by positivity))
  have h := z.nc
  have w : z.motion.Y 0 - unitDir z.β =
      (z.x.X (z.R^3) - ((z.R^3:ℝ):ℂ)*unitDir z.β)/(z.R:ℂ)^3 := by
    rw [z.motionY,add_zero,Shot.path,mul_one,Complex.ofReal_pow]
    field_simp
  rw [w,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact div_le_div_of_nonneg_right g (by positivity)

theorem baseW : ‖z.motion.W 0‖ ≤ 2/z.R^4 := by
  have p := z.pos
  have v := z.x.jet_stress p (z.passage.mark.within _
    (right_mem_Icc.mpr z.passage.mark.order))
  rw [z.motionW,add_zero,Shot.force,mul_one,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p]
  exact (div_le_div_of_nonneg_right v (by positivity)).trans (le_of_eq (by field_simp))

theorem origin : Origin z.motion := by
  have r := z.pos
  refine ⟨rfl,?_,?_⟩
  · have y := norm_add_le (z.motion.Y 0 - unitDir z.β) (unitDir z.β)
    rw [sub_add_cancel,unit_norm] at y
    have i : trackCost L/z.R^3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [z.passage.large.track,pow_pos r 3]
    linarith only [z.baseY,i,y]
  · exact z.baseW.trans (div_le_self (by norm_num) (one_le_pow₀ z.passage.one))

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.baseY
#print axioms ClosedSimilarity.Limits.Ray.Run.baseW
#print axioms ClosedSimilarity.Limits.Ray.Run.origin
