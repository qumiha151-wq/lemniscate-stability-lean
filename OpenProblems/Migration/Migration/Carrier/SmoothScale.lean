import Migration.Carrier.QuadraticDefect
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth dependence of the scaled quantities on an arbitrary collection of parameters -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}

theorem castC {e : E → ℝ} (d : ContDiffAt ℝ ∞ e y) :
    ContDiffAt ℝ ∞ (fun w => (e w : ℂ)) y :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp y d

theorem bar {f : E → ℂ} (d : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun w => conj (f w)) y :=
  Complex.conjCLE.contDiff.contDiffAt.comp y d

theorem realC {f : E → ℂ} (d : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun w => (f w).re) y :=
  Complex.reCLM.contDiff.contDiffAt.comp y d

theorem imagC {f : E → ℂ} (d : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun w => (f w).im) y :=
  Complex.imCLM.contDiff.contDiffAt.comp y d

theorem divC {f g : E → ℂ} (d : ContDiffAt ℝ ∞ f y) (e : ContDiffAt ℝ ∞ g y)
    (v : g y ≠ 0) : ContDiffAt ℝ ∞ (fun w => f w / g w) y := by
  simp only [div_eq_mul_inv]
  exact d.mul (e.inv v)

namespace Scale

structure Smooth (R : E → Scale) (y : E) : Prop where
  z : ContDiffAt ℝ ∞ (fun w => (R w).z) y
  a : ContDiffAt ℝ ∞ (fun w => (R w).a) y
  f : ContDiffAt ℝ ∞ (fun w => (R w).f) y
  g : ContDiffAt ℝ ∞ (fun w => (R w).g) y
  b : ContDiffAt ℝ ∞ (fun w => (R w).b) y
  c : ContDiffAt ℝ ∞ (fun w => (R w).c) y
  V : ContDiffAt ℝ ∞ (fun w => (R w).V) y
  W : ContDiffAt ℝ ∞ (fun w => (R w).W) y

variable {R : E → Scale} {e : E → ℝ} (d : Smooth R y) (h : ContDiffAt ℝ ∞ e y)
include d h

theorem Smooth.value : ContDiffAt ℝ ∞ (fun w => (R w).value (e w)) y :=
  d.z.add (((castC h).pow 2).mul d.f)

theorem Smooth.slope : ContDiffAt ℝ ∞ (fun w => (R w).slope (e w)) y :=
  d.a.add ((castC h).mul d.g)

theorem Smooth.q (v : (R y).value (e y) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => (R w).q (e w)) y :=
  divC (d.slope h) (d.value h) v

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.value
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.q
