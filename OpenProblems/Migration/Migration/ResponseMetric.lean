import Migration.VariationBundle

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
open PhysicalModes GeometricRate Flow
variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

/-- A single continuous positive function gives the metric on each finite
physical interval, including its left endpoint. -/
theorem speed_window (p : Evolution γ r f B A) (s : ℝ)
    (pg : Function.Periodic (γ s) period) (hr : 0 < r s) (pf : Function.Periodic (f s) period)
    (sf : ContDiff ℝ ∞ (f s)) (vel : ∀ x, HasDerivAt (γ s) ((r s:ℂ) * direction (f s x)) x)
    {T : ℝ} (hT : 0 < T) :
    ∃ R : ℝ → ℝ, Continuous R ∧ R 0 = r s ∧ (∀ u, 0 < R u) ∧
      ∀ u ∈ Icc 0 T, ∀ x, speed ((B s).position u) x = R u := by
  have cl : ClosedAngle (r s) (f s) := by
    have c : Continuous (fun x => (r s:ℂ) * direction (f s x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const))
    unfold ClosedAngle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel x)
      (c.intervalIntegrable ..)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  obtain ⟨H, θ, _, q, init, reach⟩ := launch_to_time pf sf hr cl hT
  have hH : 0 < H := (q.clock_strict hr).lt_iff_lt.mp (by rwa [runTime_zero, reach])
  have start (x : ℝ) : HasDerivAt (γ s) ((r s:ℂ) * direction (θ 0 x)) x := by
    rw [init]
    exact vel x
  obtain ⟨c, hc, _, _⟩ := q.canonical hH pg hr start
  refine ⟨radiusFromPhase (r s) θ ∘ c, (q.r_cont _).comp hc.cont, ?_,
    fun u => metric_positive hr θ (c u), ?_⟩
  · rw [Function.comp_apply, hc.start, metric_launch]
  intro u hu x
  obtain ⟨inside, value⟩ := hc.read u (by rwa [reach])
  have pos := (p.orbits s).realize hH q init (c u) inside
  rw [value] at pos
  rw [pos]
  exact uniform_native q hr _ _ _

theorem launch_speed (p : Evolution γ r f B A) (s : ℝ)
    (pg : Function.Periodic (γ s) period) (hr : 0 < r s) (pf : Function.Periodic (f s) period)
    (sf : ContDiff ℝ ∞ (f s)) (vel : ∀ x, HasDerivAt (γ s) ((r s:ℂ) * direction (f s x)) x)
    (x : ℝ) : speed ((B s).position 0) x = r s := by
  obtain ⟨_, _, e, _, read⟩ := p.speed_window s pg hr pf sf vel (T := 1) zero_lt_one
  exact (read 0 ⟨le_rfl,zero_le_one⟩ x).trans e

theorem speed_continuous (p : Evolution γ r f B A) (s : ℝ)
    (pg : Function.Periodic (γ s) period) (hr : 0 < r s) (pf : Function.Periodic (f s) period)
    (sf : ContDiff ℝ ∞ (f s)) (vel : ∀ x, HasDerivAt (γ s) ((r s:ℂ) * direction (f s x)) x) :
    ContinuousOn (fun z : ℝ × ℝ => speed ((B s).position z.1) z.2) (Ici 0 ×ˢ univ) := by
  intro z hz
  have ht : 0 < z.1 + 1 := lt_of_le_of_lt hz.1 (lt_add_one _)
  obtain ⟨R, c, _, _, read⟩ := p.speed_window s pg hr pf sf vel ht
  have ca : ContinuousAt (fun y : ℝ × ℝ => R y.1) z :=
    (c.comp continuous_fst).continuousAt
  apply ca.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
  have near : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.1 < z.1 + 1 :=
    continuousAt_fst.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with y hy ht'
  exact read y.1 ⟨hy.1, ht'.le⟩ y.2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.speed_continuous
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.launch_speed

