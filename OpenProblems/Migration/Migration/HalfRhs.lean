import Migration.HalfPhysical
import Migration.HalfTangent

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

def sourceTerms (v w j U z z₁ z₂ : ℝ) : ℝ :=
  -(5/2)*v^2*z₂+(U-5*v*w)*z₁-(3*w^2+4*v*j+(3/2)*v^4)*z

def lower (φ z : ℝ → ℝ) (x : ℝ) : ℝ :=
  sourceTerms (iteratedDeriv 1 φ x) (iteratedDeriv 2 φ x) (iteratedDeriv 3 φ x)
    (scalarU φ x) (z x) (iteratedDeriv 1 z x) (iteratedDeriv 2 z x)

def responsePath (B : Members) (c s R : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :=
  response B c s (runTime R θ t)

theorem response_rate (p : Evolution γ ρ f B A) (pos : 0 < ρ s) (h : 0 < H)
    (q : PhasePath H θ) (init : θ 0 = f s) (c : ℝ) {τ : ℝ} (ht : τ ∈ Ioo 0 H) (x : ℝ) :
    let Z := responsePath B c s (ρ s) θ
    HasDerivAt (fun t => Z t x) (lower (θ τ) (Z τ) x - iteratedDeriv 4 (Z τ) x) τ := by
  have d := p.response_native_jacobi s c pos h q init (Ioo_subset_Ioc_self ht) x
  let R := radiusFromPhase (ρ s) θ τ
  let u := runTime (ρ s) θ τ
  let Y := (B s).position u
  have rp : 0 < R := metric_positive pos θ τ
  have eq : (fun y => R*curvature Y y) = iteratedDeriv 1 (θ τ) := by
    funext y
    unfold Y u
    rw [(p.orbits s).realize h q init τ (Ioo_subset_Icc_self ht),
      Evolution.native_curvature q pos,mul_div_cancel₀ _ rp.ne']
  dsimp only at d ⊢
  apply d.congr_deriv
  rw [eq, ← iteratedDeriv_succ, ← iteratedDeriv_succ,native_drift p pos h q init ht]
  rw [show R*curvature Y x = iteratedDeriv 1 (θ τ) x from congrFun eq x]
  simp only [lower,sourceTerms,angular_iterated,responsePath]
  ring

theorem lower_per {φ z : ℝ → ℝ} (sm : ContDiff ℝ ∞ φ)
    (pf : Function.Periodic φ PhysicalModes.period)
    (pz : Function.Periodic z PhysicalModes.period) :
    Function.Periodic (lower φ z) PhysicalModes.period := by
  intro x
  simp only [lower,periodic_jet pf 1 x,periodic_jet pf 2 x,periodic_jet pf 3 x,
    scalarU_periodic sm pf x,pz x,periodic_jet pz 1 x,periodic_jet pz 2 x]

theorem drift_cont (q : PhasePath H θ) : Continuous (fun w : ℝ × ℝ => scalarU (θ w.1) w.2) := by
  have c : Continuous (fun z : ℝ × ℝ => integralStress (θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t x => stress (θ t) x-average (stress (θ t)))
      (q.stress_cont.sub (q.mean_cont.comp continuous_fst))
  have ac : Continuous (fun t => average (integralStress (θ t))) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => integralStress (θ t) x) c 0 PhysicalModes.period).div_const _
  exact (c.sub (ac.comp continuous_fst)).sub ((q.joint 1).mul (q.joint 2))

theorem lower_cont (q : PhasePath H θ) {z : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (j : ∀ m : ℕ, ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (z w.1) w.2) S) :
    ContinuousOn (fun w : ℝ × ℝ => lower (θ w.1) (z w.1) w.2) S := by
  have c : ContinuousOn (fun w : ℝ × ℝ => z w.1 w.2) S := by
    simpa only [iteratedDeriv_zero] using j 0
  have v := (q.joint 1).continuousOn (s:=S)
  have w := (q.joint 2).continuousOn (s:=S)
  have y := (q.joint 3).continuousOn (s:=S)
  have t := (drift_cont q).continuousOn (s:=S)
  exact (((continuousOn_const.mul (v.pow 2)).mul (j 2)).add
    ((t.sub ((continuousOn_const.mul v).mul w)).mul (j 1))).sub
    ((((continuousOn_const.mul (w.pow 2)).add ((continuousOn_const.mul v).mul y)).add
      (continuousOn_const.mul (v.pow 4))).mul c)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.response_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.lower_per
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.drift_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.lower_cont
