import Migration.HalfSmoothing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Flow Evolution
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ} {s c H : ℝ} {θ : ℝ → ℝ → ℝ}

/-- The time derivative of the chosen parametrization determines its
tangential speed. The abstract realization only specifies positions. -/
theorem native_drift (p : Evolution γ ρ f B A) (pos : 0 < ρ s) (h : 0 < H)
    (q : PhasePath H θ) (init : θ 0 = f s) {τ : ℝ} (ht : τ ∈ Ioo 0 H) (x : ℝ) :
    (radiusFromPhase (ρ s) θ τ)^3 * A s (runTime (ρ s) θ τ) x = scalarU (θ τ) x := by
  let R := radiusFromPhase (ρ s) θ τ
  let u := runTime (ρ s) θ τ
  let Y := (B s).position u
  have rp : 0 < R := metric_positive pos θ τ
  have hu : 0 < u := (runTime_zero _ _).symm.trans_lt (q.clock_strict pos ht.1)
  have atY := (p.orbits s).realize h q init τ (Ioo_subset_Icc_self ht)
  have tan : tangent Y x = direction (θ τ x) := by
    unfold Y u
    rw [atY,native_tangent q pos]
  have unit : ‖tangent Y x‖ = 1 := tangent_unit ((B s).immersion _ hu) x
  have dp := (B s).position_time_hasDerivAt (show runTime (ρ s) θ τ ∈ Ioi (0:ℝ) from hu) x
  have d : HasDerivAt (fun v => (B s).position (runTime (ρ s) θ v) x)
      (R^4 • (B s).velocity u x) τ :=
    dp.scomp τ (q.clock_rate (ρ s) τ)
  have dn := q.nativeX_rate (γ s 0) (ρ s) ht x
  have ev : (fun v => (B s).position (runTime (ρ s) θ v) x) =ᶠ[𝓝 τ]
      (fun v => nativeX (γ s 0) (ρ s) θ v x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
    exact congrFun ((p.orbits s).realize h q init v (Ioo_subset_Icc_self hv)) x
  have eq : R^4 • (B s).velocity u x = (R:ℂ)*AngleRecovery.velocity (θ τ) x :=
    d.unique (dn.congr_of_eventuallyEq ev)
  have proj := congrArg (fun w : ℂ => inner ℝ w (tangent Y x)) eq
  have orth : inner ℝ (Complex.I*tangent Y x) (tangent Y x) = 0 := by
    rw [real_inner_comm]
    exact tangent_normal_orthogonal (γ:=Y) x
  rw [real_inner_smul_left,← Complex.real_smul,real_inner_smul_left,
    AngleRecovery.velocity,← tan,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,orth,unit,one_pow,mul_one,mul_zero,add_zero] at proj
  change R^3 * A s u x = _
  rw [← p.tangent s u hu,frameTangential]
  apply mul_left_cancel₀ rp.ne'
  change R * (R^3 * inner ℝ ((B s).velocity u x) (tangent Y x)) = _
  rw [← mul_assoc,← pow_succ']
  exact proj

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.native_drift
