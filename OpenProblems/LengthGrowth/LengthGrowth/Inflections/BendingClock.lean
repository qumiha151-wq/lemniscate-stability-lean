import LengthGrowth.Inflections.PhysicalEnergy

/-! # Physical time and the logarithmic offset after an arbitrary delayed start -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

def dilation (t : ℝ) := (1+2*t)^((1:ℝ)/4)

theorem affine_ratio (δ : ℝ) :
    Tendsto (fun t : ℝ => (δ+2*t)/t) atTop (𝓝 2) := by
  have h := ((tendsto_const_nhds (x:=δ)).div_atTop
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).add_const 2
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id_eq,add_div,mul_div_cancel_right₀ _ ht.ne']

theorem scale_ratio {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun t => dilation t / loopScale (t+b)) atTop (𝓝 1) := by
  have h := (affine_ratio 1).div (affine_ratio (Real.exp 2 + 2*b)) (by norm_num)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)] at h
  have v := h.rpow_const (p:=1/4) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ht.ne',dilation,loopScale_eq (by linarith : 0 ≤ t+b),
    show Real.exp 2 + 2*(t+b) = Real.exp 2 + 2*b + 2*t by ring,
    Real.div_rpow (by positivity) (by positivity)]

theorem clock_offset {b : ℝ} (d : 0 ≤ b) :
    Tendsto (fun t => 2*loopClock (t+b) - Real.log t) atTop (𝓝 (Real.log 2)) := by
  apply ((affine_ratio (Real.exp 2+2*b)).log (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Real.log_div (by positivity) ht.ne',loopClock,
    show Real.exp 2 + 2*(t+b) = Real.exp 2 + 2*b + 2*t by ring]
  ring

theorem log_normalize {f : ℝ → ℝ} {c d : ℝ}
    (p : Tendsto (fun t => f t - c*Real.log t) atTop (𝓝 d)) :
    Tendsto (fun t => f t / Real.log t) atTop (𝓝 c) := by
  have g := (p.div_atTop Real.tendsto_log_atTop).add_const c
  rw [zero_add] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [sub_div,mul_div_cancel_right₀ _ (Real.log_pos ht).ne',sub_add_cancel]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.scale_ratio
#print axioms LengthGrowth.Inflections.clock_offset
#print axioms LengthGrowth.Inflections.log_normalize
