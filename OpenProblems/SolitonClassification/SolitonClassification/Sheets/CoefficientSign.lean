import SolitonClassification.Sheets.LongitudinalPrimitive

/-! # At every point of a nondegenerate limit ellipse the splitting coefficient is nonzero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem ordinate_product {t : ℝ} (i : 0<t) (H : ℝ) :
    width t H*ordinate t H= -D*t := body_y i (anomaly t H)

theorem coefficient_ne {θ : ℝ} (k : Zero θ) {z : Frame} (i : 0<z.1.2) (e : z.1.1.2≠0) :
    coefficient θ z≠0 := by
  have a : atPhase vW θ≠0 := by rcases k.unit with b|b <;> rw [b] <;> norm_num
  exact div_ne_zero (mul_ne_zero (mul_ne_zero pi_pos.ne' e) a) (by positivity)

def modelEnd (σ t H b : ℝ) := spinModel σ t H 1-((0:Body),b)

theorem end_data {t : ℝ} (i : 0<t) (σ H b : ℝ) :
    0<(modelEnd σ t H b).1.2 ∧
    (modelEnd σ t H b).1.2*(modelEnd σ t H b).1.1.2=σ*(-D*t) := by
  simp only [modelEnd,spinModel,Prod.fst_sub,sub_zero,modelPath,ellipsePoint,one_mul,
    mul_one,zero_add]
  exact ⟨width_pos i _,by rw [mul_left_comm,ordinate_product i]⟩

theorem model_nonzero {θ σ t : ℝ} (k : Zero θ) (h : Sign σ) (i : 0<t) (H b : ℝ) :
    coefficient θ (modelEnd σ t H b)≠0 := by
  obtain ⟨w,e⟩ := end_data i σ H b
  apply coefficient_ne k w
  have u : σ*(-D*t)≠0 := mul_ne_zero h.ne (mul_ne_zero (neg_ne_zero.mpr D_pos.ne') i.ne')
  rw [←e] at u
  exact right_ne_zero_of_mul u
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.model_nonzero
