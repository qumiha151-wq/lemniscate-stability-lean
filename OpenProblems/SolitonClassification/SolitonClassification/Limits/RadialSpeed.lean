import SolitonClassification.Limits.ResidualVelocity

/-! # The scalar speed of the limiting radius is one or zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem still (h : 0<‖W s‖) : HasDerivAt (reach Y W) 0 s := by
  apply (hasDerivAt_const s (reach Y W s)).congr_of_eventuallyEq
  filter_upwards [(a.span_open s).eventually_mem (start h)] with y hy
  exact congrArg Real.sqrt (a.energy h hy)

theorem changing (w : ∀ᶠ y in 𝓝 s, W y=0) (p : 0<‖Y s‖) :
    |deriv (reach Y W) s|=1 := by
  have g : ∀ᶠ y in 𝓝 s, W y=0 ∧ 0<‖Y y‖ :=
    w.and (a.yc.norm.continuousAt.eventually (lt_mem_nhds p))
  obtain ⟨r,i,m⟩ := Metric.eventually_nhds_iff_ball.mp g
  obtain ⟨b,v,u,k,f⟩ := a.radial_segment (convex_ball s r) Metric.isOpen_ball
    (Metric.mem_ball_self i) (fun y j => (m y j).1) (fun y j => (m y j).2)
  have d : ∀ᶠ x in 𝓝 s, reach Y W x=|x-b| := by
    filter_upwards [Metric.ball_mem_nhds s i] with x hx
    obtain ⟨j,l⟩ := f _ (subset_closure hx)
    rw [reach_zero l,j,norm_mul,u,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have l : s≠b := by rintro rfl;exact k (Metric.mem_ball_self i)
  rcases lt_or_gt_of_ne l with j|j
  · have t : HasDerivAt (reach Y W) (-1) s := by
      apply ((hasDerivAt_id' s).sub_const b).neg.congr_of_eventuallyEq
      filter_upwards [d,gt_mem_nhds j] with y hy z
      exact hy.trans (abs_of_neg (sub_neg.mpr z))
    rw [t.deriv,abs_neg,abs_one]
  have t : HasDerivAt (reach Y W) 1 s := by
    apply ((hasDerivAt_id' s).sub_const b).congr_of_eventuallyEq
    filter_upwards [d,lt_mem_nhds j] with y hy z
    exact hy.trans (abs_of_pos (sub_pos.mpr z))
  rw [t.deriv,abs_one]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.still
#print axioms ClosedSimilarity.Limits.Chain.changing
