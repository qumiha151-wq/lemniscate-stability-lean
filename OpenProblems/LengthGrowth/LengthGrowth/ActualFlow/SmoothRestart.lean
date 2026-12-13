import LengthGrowth.ActualFlow.PureOutcome

/-! Restart a normal free elastic loop one time unit later. This
moves the initial slice into the open smoothness domain and leaves
the leading length coefficient unchanged. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

def afterOne (X : ℝ → ℝ → ℝ) (t z : ℝ) := X (t+1) z

variable {X Y θ K P S V : ℝ → ℝ → ℝ}

theorem FreeLoop.after_one (h : FreeLoop X Y θ K P S V) :
    FreeLoop (afterOne X) (afterOne Y) (afterOne θ) (afterOne K)
      (afterOne P) (afterOne S) (afterOne V) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t+1 := add_nonneg ht zero_le_one
  refine ⟨fun t ht => h.closed _ (hp t ht),fun t ht => h.zero_turn _ (hp t ht),
    fun t ht => h.smooth _ (hp t ht),fun t ht => h.immersed _ (hp t ht),
    fun t ht => h.tangent _ (hp t ht),fun t ht => h.curvature _ (hp t ht),
    fun t ht => h.first _ (hp t ht),fun t ht => h.second _ (hp t ht),?_⟩
  intro t ht z
  obtain ⟨dx,dy⟩ := h.velocity _ (hp t ht) z
  have hd := (hasDerivAt_id' t).add_const 1
  simpa only [afterOne,Function.comp_def,mul_one] using
    And.intro (dx.comp t hd) (dy.comp t hd)

theorem after_one_smooth
    (hf : ContDiffOn ℝ ∞ (Function.uncurry X) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ))) :
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ ∞ (Function.uncurry (afterOne X)) p := by
  intro p hp
  have hu : (p.1+1,p.2) ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) :=
    ⟨add_pos_of_nonneg_of_pos hp zero_lt_one,mem_univ _⟩
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1+1,q.2)) p := by fun_prop
  exact (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hu)).comp p hs

private theorem restart_ratio :
    Tendsto (fun t : ℝ => (t+1)/t) atTop (𝓝 1) := by
  have hr := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).const_add 1
  rw [add_zero] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id_eq,add_div,div_self ht.ne']

private theorem restart_log :
    Tendsto (fun t : ℝ => Real.log (t+1) / Real.log t) atTop (𝓝 1) := by
  have hr := ((restart_ratio.log one_ne_zero).div_atTop Real.tendsto_log_atTop).const_add 1
  rw [add_zero] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := zero_lt_one.trans ht
  rw [Real.log_div (by positivity) hp.ne',sub_div,div_self (Real.log_pos ht).ne',
    add_sub_cancel]

private theorem restart_power :
    Tendsto (fun t : ℝ => (t+1)^((1:ℝ)/4) / t^((1:ℝ)/4)) atTop (𝓝 1) := by
  have hr := restart_ratio.rpow_const (p := (1:ℝ)/4) (.inl one_ne_zero)
  rw [Real.one_rpow] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Real.div_rpow (by positivity) ht.le]

theorem after_one_limit {c : ℝ}
    (h : Tendsto (fun t : ℝ => planeLength (X t) (Y t) / (t^((1:ℝ)/4) * Real.log t))
      atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => planeLength (afterOne X t) (afterOne Y t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) := by
  have hs : Tendsto (fun t : ℝ => t+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with t ht
    linarith
  have hr := ((h.comp hs).mul restart_power).mul restart_log
  rw [mul_one,mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp : 0 < (t+1)^((1:ℝ)/4) * Real.log (t+1) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos (by linarith))
  change planeLength (X (t+1)) (Y (t+1)) / ((t+1)^((1:ℝ)/4) * Real.log (t+1)) *
    ((t+1)^((1:ℝ)/4) / t^((1:ℝ)/4)) * (Real.log (t+1) / Real.log t) = _
  rw [mul_assoc,div_mul_div_comm,div_mul_div_cancel₀ hp.ne']
  rfl

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.FreeLoop.after_one
#print axioms LengthGrowth.RotatingFront.Rows.Join.after_one_smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.after_one_limit
