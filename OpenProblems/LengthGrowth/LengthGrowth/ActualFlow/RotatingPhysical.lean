import LengthGrowth.ActualFlow.RotatingGrowth

noncomputable section
open Filter Topology FreeElasticScalar
namespace LengthGrowth.RotatingFront

theorem scale_shift (s : ℝ) :
    Tendsto (fun t => (fourthRoot (1+2*(t+s))*Real.log (1+2*(t+s))) /
      (fourthRoot t*Real.log t)) atTop (𝓝 (fourthRoot 2)) := by
  let k (t : ℝ) := (1+2*(t+s))/t
  have lim : Tendsto k atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := 1+2*s)).div_atTop
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).const_add 2
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change 2 + (1+2*s)/t = (1+2*(t+s))/t
    field_simp
    ring
  have hl := ((lim.log (by norm_num)).div_atTop Real.tendsto_log_atTop).const_add 1
  rw [add_zero] at hl
  have h := (lim.sqrt.sqrt).mul hl
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [lim.eventually (lt_mem_nhds (show (0:ℝ)<2 by norm_num)),
    eventually_gt_atTop (1:ℝ)] with t hp ht
  change 0 < (1+2*(t+s))/t at hp
  have tp : 0 < t := by linarith
  have pp := (div_pos_iff_of_pos_right tp).mp hp
  have lp := Real.log_pos ht
  dsimp only [k,fourthRoot]
  rw [Real.sqrt_div pp.le,Real.sqrt_div (Real.sqrt_nonneg _),Real.log_div pp.ne' tp.ne']
  field_simp
  ring

/-- The time translation used for smooth initial data preserves the physical
coefficient. In particular no eventual fourth-root upper bound is possible. -/
theorem physical_growth {L r : ℝ → ℝ} {w b : ℝ} (s : ℝ) (hw : 0 < w)
    (off : Tendsto r atTop (𝓝 b))
    (model : ∀ᶠ t in atTop, L t = 4 * fourthRoot (1+2*t) *
      (w*clock t + r (clock t))) :
    Tendsto (fun t => L (t+s)/(fourthRoot t*Real.log t)) atTop (𝓝 (2*w*fourthRoot 2)) ∧
    ∀ C : ℝ, ∀ᶠ t in atTop, C*fourthRoot t < L (t+s) := by
  have e := (growth hw off model).2
  have f : Tendsto (fun t : ℝ => t+s) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_add (tendsto_const_nhds (x := s))
  have g := (e.comp f).mul (scale_shift s)
  have p : Tendsto (fun t => L (t+s)/(fourthRoot t*Real.log t)) atTop
      (𝓝 (2*w*fourthRoot 2)) := by
    apply g.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),f.eventually (eventually_gt_atTop 0)]
      with t ht hs
    change 0 < t+s at hs
    have ha : 1 < 1+2*(t+s) := by linarith
    have hb : 0 < fourthRoot (1+2*(t+s)) := by unfold fourthRoot; positivity
    have hc := Real.log_pos ha
    dsimp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (mul_ne_zero hb.ne' hc.ne')]
  refine ⟨p,fun C => ?_⟩
  have cp : 0 < 2*w*fourthRoot 2/2 := by unfold fourthRoot; positivity
  filter_upwards [p.eventually (lt_mem_nhds (show 2*w*fourthRoot 2/2 < 2*w*fourthRoot 2 by
    linarith)), Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C/(2*w*fourthRoot 2/2))),
    eventually_gt_atTop (1:ℝ)] with t hL hlog ht
  have rt : 0 < fourthRoot t := by unfold fourthRoot; have : 0 < t := by linarith
                                   positivity
  have a := (lt_div_iff₀ (mul_pos rt (Real.log_pos ht))).mp hL
  have d := mul_lt_mul_of_pos_right ((div_lt_iff₀ cp).mp hlog) rt
  linarith only [a,d]

end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.physical_growth
