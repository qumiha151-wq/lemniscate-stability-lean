import SolitonClassification.Limits.ClosedPeriod

/-! # Closed periods pass to a nonconstant limit without collapsing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem period_limit {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {u : ℕ → ℝ} {L : ℝ}
    (p : ∀ n, Function.Periodic (f n) (u n))
    (a : ∀ x, Tendsto (fun q => f q.1 q.2) (focus x) (𝓝 (F x)))
    (v : Tendsto u atTop (𝓝 L)) : Function.Periodic F L := by
  intro x
  have k := (a (x+L)).comp (tendsto_id.prodMk (v.const_add x))
  exact tendsto_nhds_unique k (((a x).comp (at_focus x)).congr fun n => (p n x).symm)

theorem no_collapse {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {u : ℕ → ℝ}
    (p : ∀ n, Function.Periodic (f n) (u n)) (u0 : ∀ n, 0<u n)
    (a : ∀ x, Tendsto (fun q => f q.1 q.2) (focus x) (𝓝 (F x)))
    (v : Tendsto u atTop (𝓝 0)) : deriv F 0=0 := by
  have e : F=fun _ => F 0 := by
    funext x
    choose y hy k using fun n => (p n).exists_mem_Ico (u0 n) x 0
    have l := squeeze_zero (fun n => (hy n).1)
      (fun n => le_of_lt (by simpa only [zero_add] using (hy n).2)) v
    exact tendsto_nhds_unique ((a x).comp (at_focus x))
      (((a 0).comp (tendsto_id.prodMk l)).congr fun n => (k n).symm)
  rw [e,deriv_const']

structure ClosedTrace (Y W : ℝ → ℂ) (L : ℝ)  : Prop extends Trace Y W where
  positive : 0<L
  yp : Function.Periodic Y L
  wp : Function.Periodic W L
  chord : ∀ s t, dist (Y s) (Y t) ≤ dist s t

theorem Profile.closed_trace {p : ℕ → Profile} {Y W : ℝ → ℂ} {L : ℝ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (h : Tendsto (fun n => (p n).length) atTop (𝓝 L)) : ClosedTrace Y W L := by
  have g := Profile.trace a
  refine ⟨g,?_,period_limit (fun n => (p n).closed) a.pos h,
    period_limit (fun n => (p n).stress_closed) a.stress h,fun s t => ?_⟩
  · have j := ge_of_tendsto h (Eventually.of_forall fun n => (p n).length_pos.le)
    refine j.lt_of_ne ?_
    intro e
    subst L
    have k := no_collapse (fun n => (p n).closed) (fun n => (p n).length_pos) a.pos h
    have w := g.speed g.peak_pos
    rw [k,norm_zero] at w
    exact γ_pos.ne w
  exact le_of_tendsto ((a.point s).dist (a.point t))
    (Eventually.of_forall fun n => (p n).lipschitz s t)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.no_collapse
#print axioms ClosedSimilarity.Limits.Profile.closed_trace
