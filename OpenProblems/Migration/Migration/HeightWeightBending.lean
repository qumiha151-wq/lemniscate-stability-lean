import Migration.ResponseFrame
import Migration.VariationBundle

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
open Flow GeometricRate PhysicalModes RestartTube
variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

theorem native_curvature {H a : ℝ} {θ : ℝ → ℝ → ℝ} (q : PhasePath H θ) (ha : 0 < a)
    (b : ℂ) (t x : ℝ) :
    curvature (nativeX b a θ t) x = iteratedDeriv 1 (θ t) x / radiusFromPhase a θ t := by
  have frame : AngularSlice (nativeX b a θ t) (fun u => direction (θ t u))
      (iteratedDeriv 1 (θ t)) (iteratedDeriv 2 (θ t)) (radiusFromPhase a θ t) := by
    refine ⟨metric_positive ha θ t, fun u => (q.nativeX_space b a t u).deriv,
      fun _ => ProjectedAngle.unit_direction _, fun u => direction_rate ?_, diff_jet (q.smooth t) 1⟩
    simpa only [iteratedDeriv_zero] using diff_jet (q.smooth t) 0 u
  exact (frame.components x).1

/-- The physical bending integral is the native first moment divided by
the spatial speed. -/
theorem native_bending {H a : ℝ} {θ : ℝ → ℝ → ℝ} (q : PhasePath H θ) (ha : 0 < a)
    (b : ℂ) (t : ℝ) :
    (∫ x in (0:ℝ)..period, curvature (nativeX b a θ t) x ^ 2 * speed (nativeX b a θ t) x) =
      jetEn 1 (θ t) / radiusFromPhase a θ t := by
  rw [jetEn, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [native_curvature q ha, uniform_native q ha]
  field_simp [(metric_positive ha θ t).ne']

/-- One common constant controls the total squared curvature and inverse
length along the complete orbit at every positive physical time. -/
theorem bend_and_speed (p : Evolution γ r f B A) (s : ℝ)
    (pg : Function.Periodic (γ s) period) (hr : 0 < r s) (pf : Function.Periodic (f s) period)
    (sf : ContDiff ℝ ∞ (f s)) (vel : ∀ x, HasDerivAt (γ s) ((r s:ℂ) * direction (f s x)) x)
    {K t : ℝ} (kp : 0 < K) (base : jetEn 1 (f s) ≤ K^2 * r s) (ht : 0 < t) :
    (∫ x in (0:ℝ)..period, curvature ((B s).position t) x ^ 2 * speed ((B s).position t) x)
      ≤ K^2 ∧ ∃ R : ℝ, 0 < R ∧ (∀ x, speed ((B s).position t) x = R) ∧ 1/(period*R) ≤ K^2 := by
  have cl : ClosedAngle (r s) (f s) := by
    have c : Continuous (fun x => (r s:ℂ) * direction (f s x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const))
    unfold ClosedAngle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel x)
      (c.intervalIntegrable ..)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  obtain ⟨H,θ,_,q,start,reach⟩ := launch_to_time pf sf hr cl ht
  have hp : 0 < H := (q.clock_strict hr).lt_iff_lt.mp (by rwa [runTime_zero,reach])
  have endpt : H ∈ Icc 0 H := ⟨hp.le,le_rfl⟩
  have initial : jetEn 1 (θ 0) ≤ K^2 * r s := by rwa [start]
  have closed : (∫ x in (0:ℝ)..period, density (radiusFromPhase (r s) θ) θ 0 x) = 0 := by
    simpa only [ClosedAngle, density, metric_launch, start] using cl
  have pos := metric_positive hr θ H
  have low := q.radius_lower hr (pow_pos kp 2) initial closed endpt
  rw [← reach, (p.orbits s).realize hp q start H endpt, native_bending q hr]
  refine ⟨(div_le_iff₀ pos).mpr (q.bending_bound hr initial endpt),
    radiusFromPhase (r s) θ H, pos, uniform_native q hr _ _, ?_⟩
  rw [div_le_iff₀ (mul_pos period_pos (pow_pos kp 2))] at low
  rw [div_le_iff₀ (mul_pos period_pos pos)]
  linarith only [low]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.bend_and_speed

