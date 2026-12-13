import Migration.VariationSingle
import Migration.VariationUniform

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

abbrev Members := ℝ → SmoothPeriodicImmersion (Ioi 0)

structure Evolution (γ : ℝ → ℝ → ℂ) (r : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (B : Members) (A : ℝ → ℝ → ℝ → ℝ) : Prop where
  orbits : ∀ s, CompleteOrbit (γ s) (r s) (f s) (B s).position (A s)
  smooth : SmoothPeriodicImmersion.SmoothLaunchFamily univ B
  periods : ∀ s, (B s).period = period
  elastic : ∀ s, (B s).HasElasticNormalVelocity
  tangent : ∀ s t, 0 < t → (B s).frameTangential t = A s t
  uniform : ∀ s t, 0 < t → ∃ R : ℝ, 0 < R ∧ ∀ x, speed ((B s).position t) x = R

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

/-- The solution in physical coordinates, ready to apply the first variation
formula. No separate solution family or regularity assumptions are needed. -/
theorem construct_evolution
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) period)
    (pg : ∀ s, Function.Periodic (γ s) period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x) :
    ∃ B A, Evolution γ r f B A := by
  obtain ⟨X,A,orb,sm⟩ := global_family sf sr sb hr pf pg vel
  choose B eq per flow tan using fun s => as_immersion_full (orb s).motion (at_member sm s)
  refine ⟨B,A,?_,?_,per,flow,tan,?_⟩
  · intro s
    rw [eq]
    exact orb s
  · exact sm.congr (fun z _ => congrFun (congrFun (eq z.1) z.2.1) z.2.2)
  · intro s t ht
    rw [eq]
    exact uniform_time (orb s) (pg s) (hr s) (pf s)
      (sf.comp ((contDiff_const (c:=s)).prodMk contDiff_id)) (vel s) ht

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.construct_evolution
