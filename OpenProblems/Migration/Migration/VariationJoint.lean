import Migration.VariationPartial
import Migration.VariationAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
variable {H : ℝ} {n : ℕ} {F G : Family}
set_option maxHeartbeats 900000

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

/-- Trade each time jet for one order of joint differentiability on the open interval. -/
theorem Jets.joint (p : Jets H n F) :
    ContDiffOn ℝ n (Function.uncurry F) ((univ : Set Plane) ×ˢ Ioo 0 H) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact inside_continuous p.regular
  | succ n ih =>
    have prev := p.down
    obtain ⟨hf, G, r, q⟩ := p
    have hp : ContDiffOn ℝ n (planePart F) (zone H) :=
      ((ih (prev.partialAlong (1,0))).smul contDiffOn_const).add
        ((ih (prev.partialAlong (0,1))).smul contDiffOn_const)
    have hd : ContDiffOn ℝ n (jointPart F G) (zone H) :=
      (hp.clm_comp contDiffOn_const).add ((ih q).smul contDiffOn_const)
    have d := joint_derivative hf q.regular r
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioo)]
    exact ⟨fun z hz => (d z hz).differentiableAt.differentiableWithinAt,
      by simp, hd.congr fun z hz => (d z hz).fderiv⟩

theorem joint_smooth {H : ℝ} {F : Family} (p : ∀ n : ℕ, Jets H n F) :
    ContDiffOn ℝ ∞ (Function.uncurry F) ((univ : Set Plane) ×ˢ Ioo 0 H) :=
  contDiffOn_infty.mpr (fun n => (p n).joint)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.joint_smooth

