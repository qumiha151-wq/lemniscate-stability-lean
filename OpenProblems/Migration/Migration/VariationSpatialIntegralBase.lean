import Migration.VariationJets

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev SpatialPaths (H : ℝ) := C(Icc (0:ℝ) period, TimePath H)

/-- Integrate paths over the spatial period. Evaluation at each time
commutes with this bounded linear map. -/
private def integratePaths (H : ℝ) : SpatialPaths H →L[ℝ] TimePath H := by
  let L : SpatialPaths H →ₗ[ℝ] TimePath H :=
    { toFun := fun U => ∫ x in (0:ℝ)..period, IccExtend period_pos.le U x
      map_add' := fun U V => intervalIntegral.integral_add
        ((continuous_IccExtend_iff.mpr U.continuous).intervalIntegrable ..)
        ((continuous_IccExtend_iff.mpr V.continuous).intervalIntegrable ..)
      map_smul' := fun r U => intervalIntegral.integral_smul r (IccExtend period_pos.le U) }
  refine LinearMap.mkContinuous (σ:=RingHom.id ℝ) (E:=SpatialPaths H) (F:=TimePath H)
    L period ?_
  intro U
  change ‖∫ x in (0:ℝ)..period, IccExtend period_pos.le U x‖ ≤ period * ‖U‖
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖U‖) ?_).trans_eq ?_
  · intro x _
    exact U.norm_coe_le_norm (projIcc (0:ℝ) period period_pos.le x)
  · rw [sub_zero, abs_of_pos period_pos, mul_comm]

private theorem integratePaths_eval {H : ℝ} (U : SpatialPaths H) (t : Icc (0:ℝ) H) :
    integratePaths H U t = ∫ x in (0:ℝ)..period, IccExtend period_pos.le U x t := by
  let L : TimePath H →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hu : IntervalIntegrable (IccExtend period_pos.le U) volume 0 period :=
    (continuous_IccExtend_iff.mpr U.continuous).intervalIntegrable 0 period
  exact (L.intervalIntegral_comp_comm hu).symm

/-- A smooth spatial endpoint may cross zero. Oriented integrals obey
the same rescaling identity for either sign, also when the scale vanishes. -/
theorem Regular.spatialIntegral {H : ℝ} {F : Family} (p : Regular H F)
    {c : Plane → ℝ} (hc : ContDiff ℝ ∞ c) :
    Regular H (fun z t => ∫ x in (0:ℝ)..c z, F (z.1,x) t) := by
  obtain ⟨W,sw,rep⟩ := p
  let a := fun z => c z / period
  have ha : ContDiff ℝ ∞ a := hc.div_const period
  let g := fun y : Plane × ℝ => W (y.1.1,a y.1*y.2)
  have hg : ContDiff ℝ ∞ g :=
    sw.comp ((contDiff_fst.comp contDiff_fst).prodMk ((ha.comp contDiff_fst).mul contDiff_snd))
  let U : Plane → SpatialPaths H := fun z =>
    ⟨fun x => g (z,(x:ℝ)), hg.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have su := smooth_on_compact_parameter hg U (fun _ _ => rfl)
  have si : ContDiff ℝ ∞ (integratePaths H) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=SpatialPaths H) (F:=TimePath H) (integratePaths H)
  refine ⟨fun z => a z • integratePaths H (U z), ha.smul (si.comp su), ?_⟩
  intro z t
  change a z • integratePaths H (U z) t = _
  rw [integratePaths_eval]
  have eq : (∫ x in (0:ℝ)..period, IccExtend period_pos.le (U z) x t) =
      ∫ x in (0:ℝ)..period, F (z.1,a z*x) t := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le period_pos.le] at hx
    rw [IccExtend_of_mem _ _ hx]
    exact rep (z.1,a z*x) t
  rw [eq, intervalIntegral.smul_integral_comp_mul_left (fun x => F (z.1,x) t),
    mul_zero, show a z * period = c z from div_mul_cancel₀ _ period_pos.ne']

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Regular.spatialIntegral
