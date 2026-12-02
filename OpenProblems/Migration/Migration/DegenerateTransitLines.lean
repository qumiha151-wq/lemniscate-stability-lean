import Migration.PhysicalMaterialRecrossing
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

/-- A line is indexed by its slope parameter and its height in the chart y+d*x. -/
def degenerateTransitLines (D : Set (ℝ×ℝ)) : Set (ℝ×ℝ) :=
  {z | ∃p∈D,force (c.position p.1) p.2=0 ∧
    (normal (c.position p.1) p.2).im+z.1*(normal (c.position p.1) p.2).re=0 ∧
    (c.position p.1 p.2).im+z.1*(c.position p.1 p.2).re=z.2}

/-- The line parameters of a simultaneous zero of the physical force and
projected normal have planar measure zero on closed spacetime patches with
countable force-zero spatial fibers. -/
theorem degenerateTransitLines_null {D : Set (ℝ×ℝ)}
    (closed : IsClosed D) (domain : D ⊆ I ×ˢ (univ : Set ℝ))
    (fibers : ∀t : ℝ, {u : ℝ | (t,u)∈D ∧ force (c.position t) u=0}.Countable) :
    volume (c.degenerateTransitLines D)=0 := by
  let F := fun p : ℝ×ℝ=>force (c.position p.1) p.2
  let N := fun p : ℝ×ℝ=>normal (c.position p.1) p.2
  let X := fun p : ℝ×ℝ=>c.position p.1 p.2
  let Z := D ∩ F ⁻¹' {0}
  let U := Z ∩ {p | (N p).re≠0}
  let slope := fun p : ℝ×ℝ=> -(N p).im/(N p).re
  let G := fun p : ℝ×ℝ=>(slope p,(X p).im+slope p*(X p).re)
  have zclosed : IsClosed Z :=
    (c.force_joint_smooth.continuousOn.mono domain).preimage_isClosed_of_isClosed closed isClosed_singleton
  have null : volume Z=0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply zclosed.measurableSet]
    have zero (t : ℝ) : volume (Prod.mk t ⁻¹' Z)=0 := (fibers t).measure_zero volume
    simp_rw [zero]; simp
  have uz : U ⊆ Z := inter_subset_left
  have ud : U ⊆ I ×ˢ (univ : Set ℝ) := fun p hp=>domain ((uz hp).1)
  have nd : DifferentiableOn ℝ N U := (c.normal_joint_smooth.differentiableOn (by simp)).mono ud
  have xd : DifferentiableOn ℝ X U := (c.joint_smooth.differentiableOn (by simp)).mono ud
  have ndIm : ContDiffOn ℝ ∞ (fun p=>(N p).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn (c.normal_joint_smooth.mono ud)
  have ndRe : ContDiffOn ℝ ∞ (fun p=>(N p).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn (c.normal_joint_smooth.mono ud)
  have sd : DifferentiableOn ℝ slope U := by
    simpa only [slope,div_eq_mul_inv,Pi.inv_def] using
      (ndIm.neg.mul (ndRe.inv (fun (p : ℝ×ℝ) (hp : p∈U)=>hp.2))).differentiableOn (by simp)
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ×ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have gd : DifferentiableOn ℝ G U := sd.prodMk
    ((Complex.imCLM.differentiable.comp_differentiableOn xd).add
      (sd.mul (Complex.reCLM.differentiable.comp_differentiableOn xd)))
  apply measure_mono_null (t:=G '' U) _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume gd (measure_mono_null uz null))
  rintro ⟨d,h⟩ ⟨p,hp,zero,pn,ph⟩
  change (N p).im+d*(N p).re=0 at pn
  have non : (N p).re≠0 := by
    intro re
    have im : (N p).im=0 := by simpa only [re,mul_zero,add_zero] using pn
    have nn : N p=0 := Complex.ext re im
    have unit : ‖N p‖=1 := normal_unit (c.immersion p.1 (domain hp).1) p.2
    rw [nn,norm_zero] at unit
    norm_num at unit
  have eq : slope p=d := (div_eq_iff non).mpr (by linarith)
  exact ⟨p,⟨⟨hp,zero⟩,non⟩,Prod.ext eq (by change (X p).im+slope p*(X p).re=h; rw [eq];exact ph)⟩

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.degenerateTransitLines_null

