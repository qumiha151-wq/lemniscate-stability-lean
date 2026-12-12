import SolitonClassification.ArcData

noncomputable section
open Set Real Filter
open scoped Topology
namespace ClosedSimilarity.BernAdj
namespace ArcData

/-- The only quotient in the projected flux vanishes continuously at
the initial inflection since the phase and curvature have different orders. -/
theorem quotient_left (A : ArcData) :
    ContinuousAt (fun s => sin (A.x s)/A.k s) A.l := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (A.dx A.l).sin).div
    (hasDerivAt_iff_tendsto_slope.mp (A.dk A.l)) A.vl.ne'
  rw [continuousAt_iff_punctured_nhds]
  simp only [A.kl,A.xl,sin_zero,cos_zero,mul_zero,zero_div] at h ⊢
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t - A.l ≠ 0 := sub_ne_zero.mpr ht
  rw [Pi.div_apply,slope_def_field,slope_def_field]
  simp only [A.kl,A.xl,sin_zero,sub_zero]
  exact div_div_div_cancel_right₀ ne _ _

theorem test_end (A : ArcData) :
    ∃ b ∈ Ioo A.l A.r, A.x b=arccos (-(2:ℝ)/3) := by
  have c : Continuous A.x := continuous_iff_continuousAt.mpr (fun s => (A.dx s).continuousAt)
  have ang : arccos (-(2:ℝ)/3) ∈ Ioo (A.x A.l) (A.x A.r) := by
    rw [A.xl,A.xr]
    exact ⟨arccos_pos.mpr (by norm_num),arccos_lt_pi.mpr (by norm_num)⟩
  exact intermediate_value_Ioo A.lr.le c.continuousOn ang

theorem increasing (A : ArcData) : StrictMonoOn A.x (Icc A.l A.r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr (fun s => (A.dx s).continuousAt)).continuousOn
  rw [interior_Icc]
  intro s hs
  rw [(A.dx s).deriv]
  have p := A.kp s hs
  positivity

private theorem stationary {f : ℝ → ℝ} {b l s v : ℝ} (df : HasDerivAt f v s)
    (hs : s ∈ Ioo l b) (vanish : ∀ t ∈ Ioo l b, f t=0) : v=0 := by
  have eq : f =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using vanish t ht
  exact df.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq eq)

/-- Vanishing of the defect on an initial open subarc calibrates the
slope at the center. This needs no sign hypothesis on the initial slope defect. -/
theorem calibrate (A : ArcData) {b : ℝ} (hb : b ∈ Ioo A.l A.r)
    (vanish : ∀ t ∈ Ioo A.l b, A.d t=0) : A.y A.l=0 := by
  have ze (s : ℝ) (hs : s ∈ Ioo A.l b) : A.z s=0 :=
    (mul_eq_zero.mp (stationary (A.dd s) hs vanish)).resolve_left
      (A.kp s ⟨hs.1,hs.2.trans hb.2⟩).ne'
  have ye : EqOn A.y (fun _ => (0:ℝ)) (Ioo A.l b) := by
    intro s hs
    have e := stationary (A.dz s) hs ze
    simpa only [vanish s hs,mul_zero,sub_zero] using e
  have cy : Continuous A.y := continuous_iff_continuousAt.mpr (fun s => (A.dy s).continuousAt)
  exact ye.closure cy continuous_const (by rw [closure_Ioo hb.1.ne]; exact ⟨le_rfl,hb.1.le⟩)

end ArcData
end ClosedSimilarity.BernAdj
#print axioms ClosedSimilarity.BernAdj.ArcData.quotient_left
#print axioms ClosedSimilarity.BernAdj.ArcData.calibrate
