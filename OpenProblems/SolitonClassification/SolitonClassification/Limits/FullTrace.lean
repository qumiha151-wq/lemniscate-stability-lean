import SolitonClassification.Limits.RadialTangent

/-! # Limit data including regularity on the zero-stress region -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem continuity_of_local_focus {f : ℕ × ℝ → ℂ} {F : ℝ → ℂ} {x : ℝ}
    (g : ∀ᶠ y in 𝓝 x, Tendsto f (focus y) (𝓝 (F y))) : ContinuousAt F x := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε p
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp g.self_of_nhds (ε/2) (by positivity))
  filter_upwards [hQ,g] with y hy gy
  have z := gy.comp (at_focus y)
  apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
  exact le_of_tendsto (z.dist tendsto_const_nhds)
    (hP.mono fun _ hn => (h hn hy).le)

structure FullTrace (Y W : ℝ → ℂ) : Prop extends Trace Y W where
  chord : ∀ s t, dist (Y s) (Y t) ≤ dist s t
  bound : ∀ s, ‖Y s‖ ≤ Profile.radiusBound
  stress_chord : ∀ s t, dist (W s) (W t) ≤ Profile.universal*dist s t
  radial : ∀ ⦃x⦄, (∀ᶠ y in 𝓝 x, W y=0) → 0<‖Y x‖ →
    HasDerivAt Y (deriv Y x) x ∧ ‖deriv Y x‖=1 ∧
    (deriv Y x=axis Y x ∨ deriv Y x= -axis Y x)
  smooth : ∀ ⦃x⦄, (∀ᶠ y in 𝓝 x, W y=0) → 0<‖Y x‖ → ContinuousAt (deriv Y) x

theorem Profile.full_trace {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) : FullTrace Y W := by
  refine ⟨trace a,fun s t => ?_,fun s => ?_,fun s t => ?_,
    fun _ h g => a.radial_derivative h g,fun x h g => ?_⟩
  · exact le_of_tendsto ((a.point s).dist (a.point t))
      (Eventually.of_forall fun n => (p n).lipschitz s t)
  · exact le_of_tendsto (a.point s).norm
      (Eventually.of_forall fun n => (p n).position_bound s)
  · apply le_of_tendsto ((a.value s).dist (a.value t))
    refine Eventually.of_forall (fun n => ?_)
    exact (le_max_right _ _).trans ((p n).sized.lip universal_large s t)
  · refine continuity_of_local_focus (f:=fun q => (p q.1).slow.T q.2) ?_
    filter_upwards [eventually_eventually_nhds.mpr h,
      (trace a).yc.norm.continuousAt.eventually (lt_mem_nhds g)] with t ht u
    exact a.tangent_limit ht u

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.full_trace
