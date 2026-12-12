import LengthGrowth.ActualFlow.EndActual
import LengthGrowth.ActualFlow.RotatingPhysical

/-! The additive clock correction and the dilation factor in physical time. -/

noncomputable section
open Filter Topology FreeElasticScalar
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem scale_ratio :
    Tendsto (fun t : ℝ => (1+2*t)/t) atTop (𝓝 2) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).add_const 2
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id_eq, add_div, mul_div_cancel_right₀ _ ht.ne']

theorem arc_clock_offset :
    Tendsto (fun t : ℝ => clock t - Real.log t/2) atTop (𝓝 (Real.log 2/2)) := by
  refine ((scale_ratio.log (by norm_num)).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [clock, Real.log_div (by positivity) ht.ne', sub_div]

theorem arc_root_limit :
    Tendsto (fun t : ℝ => fourthRoot (1+2*t)/fourthRoot t) atTop (𝓝 (fourthRoot 2)) := by
  refine scale_ratio.sqrt.sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold fourthRoot
  rw [Real.sqrt_div (by positivity : 0 ≤ 1+2*t), Real.sqrt_div (Real.sqrt_nonneg _)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_clock_offset
#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_root_limit
