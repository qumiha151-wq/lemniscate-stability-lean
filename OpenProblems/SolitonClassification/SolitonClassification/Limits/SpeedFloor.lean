import SolitonClassification.Limits.MeanSpeed

/-! # A virial estimate for the universal averaged speed -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem M_bound (s : ℝ) : M s^2 ≤ 1 := by
  nlinarith [oval s,sq_nonneg (V s),sq_nonneg (M s^2-1)]

theorem gamma_floor : 1/3≤γ := by
  let f (s : ℝ) := M s*V s+3*excess s
  have k (s) : HasDerivAt f (1-3*γ+3*M s^2*(1-M s^2)) s := by
    apply (((M_d s).mul (V_d s)).add ((excess_d s).const_mul 3)).congr_deriv
    linarith [oval s]
  have v (s : ℝ) : 1-3*γ≤deriv f s := by
    rw [(k s).deriv]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (M_bound s)))
  have u := mul_sub_le_image_sub_of_le_deriv (fun s => (k s).differentiableAt) v cycle_pos.le
  have g : f cycle=f 0 := by
    simpa only [f,zero_add,Pi.mul_apply] using
      congrArg₂ (fun x y => x+3*y) ((M_p.mul V_p) 0) (excess_p 0)
  rw [g,sub_self,sub_zero] at u
  linarith [nonpos_of_mul_nonpos_left u cycle_pos]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.M_bound
#print axioms ClosedSimilarity.Limits.gamma_floor
