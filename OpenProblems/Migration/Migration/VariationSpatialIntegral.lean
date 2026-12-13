import Migration.VariationSpatialIntegralBase

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {n : ℕ} {F G : Family}

def primitiveX (F : Family) : Family := fun z t => ∫ x in (0:ℝ)..z.2, F (z.1,x) t

def meanXParam (F : Family) : Family := fun z t => average (fun x => F (z.1,x) t)

private theorem joint_slice (p : Regular H F) (a r : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => F (a,z.2) z.1) (Ioo 0 H ×ˢ uIcc 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let K := Ioo 0 H ×ˢ uIcc 0 r
  let time : K → Icc (0:ℝ) H := fun z => ⟨z.val.1, Ioo_subset_Icc_self z.property.1⟩
  have ct : Continuous time :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact p.continuous_joint.comp
    ((continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk ct)

theorem Rate.spatialIntegral (d : Rate H F G) (p : Regular H F) (q : Regular H G)
    (c : Plane → ℝ) :
    Rate H (fun z t => ∫ x in (0:ℝ)..c z, F (z.1,x) t)
      (fun z t => ∫ x in (0:ℝ)..c z, G (z.1,x) t) := by
  intro z t ht
  exact Flow.hasDerivAt_intervalIntegral_of_continuousOn
    (F:=fun t x => F (z.1,x) t) (D:=fun t x => G (z.1,x) t)
    isOpen_Ioo (joint_slice p z.1 (c z)) (joint_slice q z.1 (c z))
    (fun s hs x _ => d (z.1,x) s hs) ht

theorem Jets.spatialIntegral (p : Jets H n F) {c : Plane → ℝ} (hc : ContDiff ℝ ∞ c) :
    Jets H n (fun z t => ∫ x in (0:ℝ)..c z, F (z.1,x) t) := by
  induction n generalizing F with
  | zero => exact p.regular.spatialIntegral hc
  | succ j ih =>
    obtain ⟨q,G,d,hg⟩ := p
    exact ⟨q.spatialIntegral hc, _, d.spatialIntegral q hg.regular c, ih hg⟩

theorem Jets.primitiveX (p : Jets H n F) : Jets H n (primitiveX F) :=
  p.spatialIntegral contDiff_snd

private theorem scale_regular (p : Regular H F) (b : ℝ) :
    Regular H (fun z t => b * F z t) := by
  obtain ⟨W,sw,rep⟩ := p
  refine ⟨fun z => b • W z,sw.const_smul b,?_⟩
  intro z t
  change b * W z t = b * F z t
  rw [rep z t]

private theorem scale_jets (p : Jets H n F) (b : ℝ) :
    Jets H n (fun z t => b * F z t) := by
  induction n generalizing F with
  | zero => exact scale_regular p.regular b
  | succ j ih =>
    obtain ⟨q,G,d,hg⟩ := p
    exact ⟨scale_regular q b, fun z t => b * G z t, fun z t ht => (d z t ht).const_mul b, ih hg⟩

theorem Jets.meanXParam (p : Jets H n F) : Jets H n (meanXParam F) := by
  have q := p.spatialIntegral (contDiff_const (c:=period))
  have eq : Parametric.meanXParam F =
      (fun z t => period⁻¹ * ∫ x in (0:ℝ)..period, F (z.1,x) t) := by
    funext z t
    exact div_eq_inv_mul _ _
  rw [eq]
  exact scale_jets q period⁻¹

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.primitiveX
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.meanXParam
