import Migration.VariationPosition

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
set_option backward.isDefEq.respectTransparency false

/-- Differentiate the initial parameter with the label and native time fixed. -/
def ds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → ℝ → E) (z : Plane) (t : ℝ) : E :=
  deriv (fun s => F (s,z.2) t) z.1

variable {H : ℝ} {n : ℕ} {F : Family} {X : ComplexFamily}

private theorem launch_partial (p : Jets H n F) (z : Plane) {t : ℝ} (ht : t ∈ Icc 0 H) :
    HasDerivAt (fun s => F (s,z.2) t) (partialAlong (1,0) F z t) z.1 := by
  have h := (p.regular.slice_smooth ht).differentiable (by simp) z
  exact h.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem Jets.ds (p : Jets H n F) : Jets H n (Parametric.ds F) :=
  (p.partialAlong (1,0)).congr (fun z _ ht => (launch_partial p z ht).deriv)

theorem Jets.has_ds (p : Jets H n F) (z : Plane) {t : ℝ} (ht : t ∈ Icc 0 H) :
    HasDerivAt (fun s => F (s,z.2) t) (Parametric.ds F z t) z.1 :=
  (launch_partial p z ht).differentiableAt.hasDerivAt

theorem PlaneJets.has_ds (p : PlaneJets H n X) (z : Plane) {t : ℝ} (ht : t ∈ Icc 0 H) :
    HasDerivAt (fun s => X (s,z.2) t) (Parametric.ds X z t) z.1 := by
  have h := (p.re.has_ds z ht).ofReal_comp.add
    ((p.im.has_ds z ht).ofReal_comp.mul_const Complex.I)
  have d : DifferentiableAt ℝ (fun s => X (s,z.2) t) z.1 := by
    simpa only [Pi.add_def,Complex.re_add_im] using h.differentiableAt
  exact d.hasDerivAt

theorem PlaneJets.ds (p : PlaneJets H n X) : PlaneJets H n (Parametric.ds X) := by
  constructor
  · apply p.re.ds.congr
    intro z t ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1 (p.has_ds z ht)).deriv.symm
  · apply p.im.ds.congr
    intro z t ht
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.1 (p.has_ds z ht)).deriv.symm

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.ds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.has_ds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.PlaneJets.ds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.PlaneJets.has_ds
