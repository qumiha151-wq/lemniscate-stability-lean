import Migration.VariationTransfer
import Migration.VariationActual

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Parametric.Evolution

theorem RealizesPhase.agree {X Y : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}
    (rep : RealizesPhase X) (orb : CompleteOrbit (curve ∘ label) launchRadius phase Y A)
    {T : ℝ} (ht : 0 < T) : X T ∘ label = Y T := by
  obtain ⟨z,tr⟩ := actual_spectrum
  have pos : 0 < launchRadius := by linarith only [initial_speed]
  have cl : ClosedAngle launchRadius phase := by
    simpa only [ClosedAngle,density,metric_launch,tr.native.1] using
      tr.path.closed_start label_curve_periodic tr.velocity_start
  obtain ⟨k,ψ,hk,p,start,eq⟩ := launch_to_time phase_periodic phase_smooth pos cl ht
  have kp : 0 < k := lt_of_le_of_ne hk (by
    intro e
    rw [←e,runTime_zero] at eq
    exact ht.ne eq)
  rw [←eq]
  exact (rep kp p start _ ⟨hk,le_rfl⟩).trans (orb.realize kp p start _ ⟨hk,le_rfl⟩).symm

/-- A sufficient condition for strict migration, with only a one-sided
normal variation estimate at the highest points left as dynamic input. -/
theorem migration_of_support
    {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b : ℝ} {t C : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (endγ : γ b = curve ∘ label) (endr : r b = launchRadius) (endf : f b = phase)
    (ab : a < b) (ct : ContinuousOn t (Icc a b)) (t0 : t a = 0)
    (ht : ∀ s ∈ Ioc a b, 0 < t s) (dt : ∀ s ∈ Ioc a b, DifferentiableAt ℝ t s)
    (cc : ContinuousOn C (Icc a b)) (dc : ∀ s ∈ Ioc a b, DifferentiableAt ℝ C s)
    (start : ∀ x, (γ a x).im ≤ C a)
    (negative : C b < 0)
    (bound : ∀ (B : Members) (A : ℝ → ℝ → ℝ → ℝ), FromLaunch γ r f B A →
      ∀ s ∈ Ioc a b, ∀ x, (∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) x).im) →
        normalChange B t s x * (normal ((B s).position (t s)) x).im ≤ deriv C s) :
    ∃ z c X U, PhysicalRun z c X U ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X U) ∧ RealizesPhase X ∧
      (∀ x, 0 < (X 0 x).im) ∧ 0 < t b ∧ ∀ x, (X (t b) x).im < 0 := by
  obtain ⟨B,A,p⟩ := from_launch sf sr sb hr pf pg vel
  have top := p.support ab.le ct t0 ht dt cc dc start (bound B A p)
  have orb := p.orbits b
  rw [endγ,endr,endf] at orb
  obtain ⟨z,c,X,U,run,all,rep⟩ := actual_complete
  have h := ht b ⟨ab,le_rfl⟩
  refine ⟨z,c,X,U,run,all,rep,?_,h,?_⟩
  · intro x
    rw [run.motion.2.1]
    exact lt_of_lt_of_le (by norm_num) (certified_initial_height x)
  intro y
  obtain ⟨x,rfl⟩ := label_regular.1 y
  change ((X (t b) ∘ label) x).im < 0
  rw [rep.agree orb h]
  exact (top x).trans_lt negative

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.RealizesPhase.agree
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_support
