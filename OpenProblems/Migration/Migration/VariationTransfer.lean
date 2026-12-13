import Migration.VariationBarrier
import Migration.VariationClosed

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}


structure FromLaunch (γ : ℝ → ℝ → ℂ) (r : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (B : Members) (A : ℝ → ℝ → ℝ → ℝ)  : Prop extends Evolution γ r f B A where
  joint : ContinuousOn (positionFamily (fun s => (B s).position)) (region (Ici 0))

theorem from_launch
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x) :
    ∃ B A, FromLaunch γ r f B A := by
  obtain ⟨D,C,p⟩ := construct_evolution sf sr sb hr pf pg vel
  exact ⟨D,C,p,continuous_of_representation sf sr sb hr pf pg vel
    (fun s => (p.orbits s).realize)⟩

open Evolution

/-- Compare the final true solution to a prescribed reference endpoint.
The launch parameter runs from the reference endpoint back to the initial
curve. The observation time runs from zero to the desired physical time. -/
theorem FromLaunch.support (p : FromLaunch γ r f B A)
    {a b : ℝ} {t C : ℝ → ℝ}
    (ab : a ≤ b) (ct : ContinuousOn t (Icc a b)) (t0 : t a = 0)
    (ht : ∀ s ∈ Ioc a b, 0 < t s) (dt : ∀ s ∈ Ioc a b, DifferentiableAt ℝ t s)
    (cc : ContinuousOn C (Icc a b)) (dc : ∀ s ∈ Ioc a b, DifferentiableAt ℝ C s)
    (start : ∀ x, (γ a x).im ≤ C a)
    (rate : ∀ s ∈ Ioc a b, ∀ x,
      (∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) x).im) →
      normalChange B t s x * (normal ((B s).position (t s)) x).im ≤ deriv C s) :
    ∀ x, ((B b).position (t b) x).im ≤ C b := by
  apply p.toEvolution.compare_height p.joint ab ct t0.ge ht dt cc dc _ rate
  rw [t0,((p.orbits a).motion 1 zero_lt_one).2.1]
  exact start

theorem FromLaunch.support_abs (p : FromLaunch γ r f B A)
    {a b : ℝ} {t C : ℝ → ℝ}
    (ab : a ≤ b) (ct : ContinuousOn t (Icc a b)) (t0 : t a = 0)
    (ht : ∀ s ∈ Ioc a b, 0 < t s) (dt : ∀ s ∈ Ioc a b, DifferentiableAt ℝ t s)
    (cc : ContinuousOn C (Icc a b)) (dc : ∀ s ∈ Ioc a b, DifferentiableAt ℝ C s)
    (start : ∀ x, (γ a x).im ≤ C a)
    (rate : ∀ s ∈ Ioc a b, ∀ x,
      (∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) x).im) →
      |normalChange B t s x| ≤ deriv C s) :
    ∀ x, ((B b).position (t b) x).im ≤ C b := by
  apply p.support ab ct t0 ht dt cc dc start
  intro s hs x top
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (normal_im_le ((B s).immersion _ (ht s hs)) x)).trans
    (rate s hs x top)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.from_launch
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.support
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.support_abs
