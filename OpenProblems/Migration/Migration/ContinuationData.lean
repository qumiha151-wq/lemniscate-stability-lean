import Migration.AngularSmoothLaunch
import Migration.QuarterNativeFixed
import Migration.LaurentSlabEstimate

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000

/-- Unnormalized squared spatial derivative on the fixed parameter circle. -/
def jetEn (j : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..period, (iteratedDeriv j f x)^2

def phaseNonlin (f : ℝ → ℝ) (x : ℝ) :=
  -(5/2)*(iteratedDeriv 1 f x)^2*iteratedDeriv 2 f x +
    iteratedDeriv 1 f x * (integralStress f x-average (integralStress f))

theorem phaseRate_split (f : ℝ → ℝ) (x : ℝ) :
    phaseRate f x = -iteratedDeriv 4 f x + phaseNonlin f x := by
  unfold phaseRate phaseNonlin
  ring

theorem jetEn_nonneg (j : ℕ) (f : ℝ → ℝ) : 0 ≤ jetEn j f :=
  intervalIntegral.integral_nonneg period_pos.le (fun _ _ => sq_nonneg _)

theorem smooth_all_jets {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using sm
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem smooth_jet {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (j : ℕ) :
    Continuous (iteratedDeriv j f) := (smooth_all_jets sm j).continuous

theorem diff_jet {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((smooth_all_jets sm j).differentiable (by decide) x).hasDerivAt

theorem periodic_jet {f : ℝ → ℝ} (per : Function.Periodic f period) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) period := by
  induction j with
  | zero => simpa using per
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro x
    rw [←deriv_comp_add_const]
    exact congrArg (fun g : ℝ → ℝ => deriv g x) (funext ih)

theorem jet_edge {f : ℝ → ℝ} (per : Function.Periodic f period) (j : ℕ) :
    iteratedDeriv j f period = iteratedDeriv j f 0 := by
  simpa using periodic_jet per j 0

theorem integralStress_deriv {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (integralStress f) (stress f x - average (stress f)) x := by
  have c : Continuous (fun y => stress f y-average (stress f)) :=
    (continuous_stress (sm.of_le (by decide))).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem integralStress_cont {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    Continuous (integralStress f) :=
  continuous_iff_continuousAt.mpr fun x => (integralStress_deriv sm x).continuousAt

theorem phaseNonlin_cont {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    Continuous (phaseNonlin f) := by
  have a := smooth_jet sm 1
  have b := smooth_jet sm 2
  have c := integralStress_cont sm
  unfold phaseNonlin
  fun_prop

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phaseRate_split
