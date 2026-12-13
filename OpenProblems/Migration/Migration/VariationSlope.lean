import Migration.VariationJacobi
import Migration.VariationTop
import Migration.PhysicalRestart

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

/-- Normal derivative for a comparison in which each initial curve
has its own observation time. -/
def normalChange (B : Members) (t : ℝ → ℝ) (s x : ℝ) : ℝ :=
  launchNormal B s (t s) x - deriv t s * force ((B s).position (t s)) x

theorem top_rate (p : Evolution γ r f B A) {s x : ℝ} {t : ℝ → ℝ}
    (ht : 0 < t s) (dt : DifferentiableAt ℝ t s)
    (top : ∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) x).im) :
    HasDerivAt (fun a => ((B a).position (t a) x).im)
      (normalChange B t s x * (normal ((B s).position (t s)) x).im) s := by
  let v := launchField B s (t s) x + deriv t s • (B s).velocity (t s) x
  have d : HasDerivAt (fun a => (B a).position (t a) x) v s := by
    simpa only [zero_smul,add_zero] using launch_diagonal_hasDerivAt B isOpen_univ
      p.smooth (mem_univ s) dt.hasDerivAt (hasDerivAt_const s x) ht
  have vn : inner ℝ v (normal ((B s).position (t s)) x) = normalChange B t s x := by
    unfold v normalChange launchNormal
    rw [inner_add_left,real_inner_smul_left,←frameNormal,p.elastic s _ ht,mul_neg,sub_eq_add_neg]
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s d).congr_deriv
  exact (at_top ((B s).position_slice_smooth ht) ((B s).immersion _ ht) top v).trans
    (congrArg (· * (normal ((B s).position (t s)) x).im) vn)

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.top_rate
