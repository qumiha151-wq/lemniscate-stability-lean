import Migration.VariationComplex
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Parametric

variable {H : ℝ} {n : ℕ} {F G : Family}

/-- Interior derivatives which extend continuously to an entire convex
closure are one-sided derivatives there, including the two end times. -/
theorem derivative_to_edge {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → D} {L : E → E →L[ℝ] D} {U K : Set E}
    (op : IsOpen U) (cv : Convex ℝ U) (cl : closure U = K)
    (c : ContinuousOn f K) (d : ContinuousOn L K) (r : ∀ x ∈ U, HasFDerivAt f (L x) x)
    {x : E} (hx : x ∈ K) : HasFDerivWithinAt f (L x) K x := by
  subst K
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (r y hy).differentiableAt.differentiableWithinAt) cv op
    (fun y hy => (c y hy).mono subset_closure)
  have v : Tendsto L (𝓝[U] x) (𝓝 (L x)) := (d x hx).mono subset_closure
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (r y hy).fderiv.symm

private abbrev zone (H : ℝ) := (univ : Set Plane) ×ˢ Ioo 0 H

private theorem inside_continuous (p : Regular H F) :
    ContinuousOn (Function.uncurry F) (zone H) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply p.continuous_joint.comp (f := fun z : zone H =>
    (z.val.1, ⟨z.val.2, Ioo_subset_Icc_self z.property.2⟩))
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def planePart (F : Family) (z : Plane × ℝ) : Plane →L[ℝ] ℝ :=
  partialAlong (1,0) F z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    partialAlong (0,1) F z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem plane_hasDeriv (p : Regular H F) (z : Plane × ℝ) (hz : z ∈ zone H) :
    HasFDerivAt (fun u => F u z.2) (planePart F z) z.1 := by
  have d := (p.slice_smooth (Ioo_subset_Icc_self hz.2)).differentiable (by simp) z.1
  apply d.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  let L := fderiv ℝ (fun u => F u z.2) z.1
  change L v = L (1,0) * v.1 + L (0,1) * v.2
  calc
    _ = L (v.1 • (1,0) + v.2 • (0,1)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private def jointPart (F G : Family) (z : Plane × ℝ) : (Plane × ℝ) →L[ℝ] ℝ :=
  (planePart F z).comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
    G z.1 z.2 • ContinuousLinearMap.snd ℝ Plane ℝ

private theorem joint_derivative (p : Regular H F) (q : Regular H G) (r : Rate H F G)
    (z : Plane × ℝ) (hz : z ∈ zone H) :
    HasFDerivAt (Function.uncurry F) (jointPart F G z) z := by
  let W := fun b : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight b
  have cw : Continuous W := (show ContDiff ℝ 1 W from contDiff_const.smulRight contDiff_id).continuous
  have cp : ContinuousOn (planePart F) (zone H) :=
    ((inside_continuous (p.partialAlong (1,0))).smul continuousOn_const).add
      ((inside_continuous (p.partialAlong (0,1))).smul continuousOn_const)
  have nb : zone H ∈ 𝓝 z := (isOpen_univ.prod isOpen_Ioo).mem_nhds hz
  have da : ∀ᶠ u : Plane × ℝ in 𝓝 z,
      HasFDerivAt (fun v => F v u.2) (planePart F u) u.1 := by
    filter_upwards [nb] with u hu
    exact plane_hasDeriv p u hu
  have db : ∀ᶠ u : Plane × ℝ in 𝓝 z, HasFDerivAt (F u.1) (W (G u.1 u.2)) u.2 := by
    filter_upwards [nb] with u hu
    exact (r u.1 u.2 hu.2).hasFDerivAt
  have d := hasStrictFDerivAt_uncurry_coprod (f := F) (f₁ := fun v b => planePart F (v,b))
    (f₂ := fun v b => W (G v b)) da db (cp.continuousAt nb)
    (cw.continuousAt.comp ((inside_continuous q).continuousAt nb))
  apply d.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change planePart F z u.1 + u.2 * G z.1 z.2 = planePart F z u.1 + G z.1 z.2 * u.2
  rw [mul_comm]


private abbrev slabZone (H : ℝ) := (univ : Set Plane) ×ˢ Icc 0 H

private theorem whole_continuous (p : Regular H F) :
    ContinuousOn (Function.uncurry F) (slabZone H) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply p.continuous_joint.comp (f := fun z : slabZone H => (z.val.1, ⟨z.val.2,z.property.2⟩))
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem joint_finite (hh : 0<H) (p : Jets H n F) :
    ContDiffOn ℝ n (Function.uncurry F) ((univ : Set Plane) ×ˢ Icc 0 H) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact whole_continuous p.regular
  | succ n ih =>
    have prev := p.down
    obtain ⟨hf,G,r,q⟩ := p
    have hp : ContDiffOn ℝ n (planePart F) (slabZone H) :=
      ((ih (prev.partialAlong (1,0))).smul contDiffOn_const).add
        ((ih (prev.partialAlong (0,1))).smul contDiffOn_const)
    have hd : ContDiffOn ℝ n (jointPart F G) (slabZone H) :=
      (hp.clm_comp contDiffOn_const).add ((ih q).smul contDiffOn_const)
    have cl : closure (zone H) = slabZone H := by
      rw [zone,closure_prod_eq,closure_univ,closure_Ioo hh.ne]
    have uq : UniqueDiffOn ℝ (slabZone H) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hh)
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn uq]
    exact ⟨by simp,jointPart F G,hd,fun _ hx =>
      derivative_to_edge (isOpen_univ.prod isOpen_Ioo) (convex_univ.prod (convex_Ioo ..))
        cl (whole_continuous hf) hd.continuousOn (joint_derivative hf q.regular r) hx⟩

theorem joint_closed (hh : 0<H) (p : ∀ j : ℕ, Jets H j F) :
    ContDiffOn ℝ ∞ (Function.uncurry F) ((univ : Set Plane) ×ˢ Icc 0 H) :=
  contDiffOn_infty.mpr (fun j => joint_finite hh (p j))

theorem plane_closed (hh : 0<H) {X : ComplexFamily} (p : ∀ j, PlaneJets H j X) :
    ContDiffOn ℝ ∞ (Function.uncurry X) ((univ : Set Plane) ×ˢ Icc 0 H) := by
  have a := Complex.ofRealCLM.contDiff.comp_contDiffOn (joint_closed hh (fun n => (p n).re))
  have b := Complex.ofRealCLM.contDiff.comp_contDiffOn (joint_closed hh (fun n => (p n).im))
  exact (a.add (b.mul (contDiffOn_const (c:=Complex.I)))).congr
    fun _ _ => (Complex.re_add_im _).symm

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.derivative_to_edge
#print axioms MigrationGeometry.RestartDuhamel.Charge.joint_finite
#print axioms MigrationGeometry.RestartDuhamel.Charge.joint_closed
#print axioms MigrationGeometry.RestartDuhamel.Charge.plane_closed
