import Migration.VariationTransfer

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

namespace Evolution

/-- An observation at a parameter dependent time. At time zero the
identity is read directly from an identically zero observation clock.
At positive time it follows from the joint chain rule. -/
theorem change_clock (p : Evolution γ r f B A)
    {s : ℝ} {T : ℝ → ℝ} {Y : ℝ → ℝ → ℂ}
    (read : ∀ᶠ a in 𝓝 s, (B a).position (T a) = Y a)
    (d : DifferentiableAt ℝ T s)
    (dom : 0 < T s ∨ T = fun _ => 0) (c x : ℝ) :
    launchNormal B s (T s) x - c * force ((B s).position (T s)) x =
      inner ℝ (deriv (fun a => Y a x) s) (normal (Y s) x) +
        (deriv T s - c) * force (Y s) x := by
  have eq : (fun a => (B a).position (T a) x) =ᶠ[𝓝 s] (fun a => Y a x) := by
    filter_upwards [read] with a ha using congrFun ha x
  rw [←eq.deriv_eq,←read.self_of_nhds]
  rcases dom with pos|zero
  · have rate : HasDerivAt (fun a => (B a).position (T a) x)
        (launchField B s (T s) x + deriv T s • (B s).velocity (T s) x) s := by
      simpa only [zero_smul,add_zero] using launch_diagonal_hasDerivAt B isOpen_univ
        p.smooth (mem_univ s) d.hasDerivAt (hasDerivAt_const s x) pos
    rw [rate.deriv,inner_add_left,real_inner_smul_left,←frameNormal,p.elastic s _ pos]
    unfold launchNormal
    ring
  · subst T
    rw [deriv_const']
    unfold launchNormal launchField
    ring

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.change_clock
