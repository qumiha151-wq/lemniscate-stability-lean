import LengthGrowth.ActualFlow.EndLeading

/-! A change of initial physical time does not alter the leading constant.
The scalar asymptotic holds for every fixed real shift and every real slope. -/

noncomputable section
open Filter Topology FreeElasticScalar
namespace LengthGrowth.RotatingFront.Rows.Join

theorem read_clock_root (δ : ℝ) {ℓ : ℝ → ℝ} {ω B : ℝ}
    (h : Tendsto (fun τ => ℓ τ - ω*τ) atTop (𝓝 B)) :
    Tendsto (fun t : ℝ => 4 * fourthRoot (δ+2*t) * ℓ (Real.log (δ+2*t)/2) /
      (fourthRoot t * Real.log t)) atTop (𝓝 (2 * fourthRoot 2 * ω)) := by
  let s := (δ-1)/2
  have hs : Tendsto (fun t : ℝ => t+s) atTop atTop :=
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_add (tendsto_const_nhds (x := s))
  have ha := clock_top.comp hs
  have hm := (scale_shift s).mul (((h.comp ha).div_atTop ha).const_add ω)
  have hf := hm.const_mul 2
  rw [add_zero, ← mul_assoc] at hf
  refine hf.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with t ht
  change 0 < clock (t+s) at ht
  dsimp only [Function.comp_apply]
  rw [show δ+2*t = 1+2*(t+s) by unfold s; ring,
    show Real.log (1+2*(t+s)) = 2*clock (t+s) by unfold clock; ring,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  field_simp
  ring

private theorem fourth_power {u : ℝ} (hu : 0 ≤ u) : fourthRoot u = u^((1:ℝ)/4) := by
  rw [fourthRoot,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hu]
  norm_num

theorem read_clock (δ : ℝ) {ℓ : ℝ → ℝ} {ω B : ℝ}
    (h : Tendsto (fun τ => ℓ τ - ω*τ) atTop (𝓝 B)) :
    Tendsto (fun t : ℝ => 4 * (δ+2*t)^((1:ℝ)/4) * ℓ (Real.log (δ+2*t)/2) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * ω)) := by
  rw [← fourth_power (by norm_num : (0:ℝ) ≤ 2)]
  refine (read_clock_root δ h).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (-δ)] with t ht hd
  rw [fourth_power ht, fourth_power (by linarith : 0 ≤ δ+2*t)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_clock_root
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_clock
