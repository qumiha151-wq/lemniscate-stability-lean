import Migration.Carrier.LowBound

/-! # Recover a continuous linear map from its smooth formula by differentiation on rays -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem radial_deriv {f : E → F} (d : DifferentiableAt ℝ f 0)
    (h : ∀ s : ℝ, ∀ a, f (s • a) = s • f a) (a : E) :
    fderiv ℝ f 0 a = f a := by
  have b : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • a) := by simpa using d.hasFDerivAt
  have v : HasDerivAt (fun s : ℝ => s • a) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const a
  have z : HasDerivAt (fun s : ℝ => s • f a) (f a) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (f a)
  have w := b.comp_hasDerivAt 0 v
  simp only [Function.comp_def,h] at w
  exact w.unique z

theorem section_linear {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → E → F} {p : D}
    (d : ContDiffAt ℝ ∞ (Function.uncurry f) (p,0))
    (h : ∀ s : ℝ, ∀ a, f p (s • a) = s • f p a) (a : E) :
    fderiv ℝ (f p) 0 a = f p a :=
  radial_deriv (fixed_arg_smooth d) h a

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.radial_deriv
#print axioms MigrationGeometry.Carrier.Modulation.section_linear
