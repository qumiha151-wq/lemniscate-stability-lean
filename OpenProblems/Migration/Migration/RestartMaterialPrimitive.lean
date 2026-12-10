import Migration.RestartGaugeMetric
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow

def spatialPrimitive (f:ℝ→ℝ→ℝ) (z:ℝ×ℝ):=∫x in (0:ℝ)..z.2,f z.1 x
def partialTime (f:ℝ→ℝ→ℝ) (t x:ℝ):=deriv (fun r=>f r x) t

private theorem continuous_primitive {J:Set ℝ} {f:ℝ→ℝ→ℝ}
    (cf:ContinuousOn (Function.uncurry f) (J ×ˢ (univ:Set ℝ))) :
    ContinuousOn (spatialPrimitive f) (J ×ˢ (univ:Set ℝ)) := by
  let g:J→ℝ→ℝ:=fun t x=>f t.val x
  have cg:Continuous (Function.uncurry g) := by
    apply cf.comp_continuous (f:=fun z:J×ℝ=>(z.1.val,z.2))
    · exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    · intro z
      exact ⟨z.1.property,mem_univ _⟩
  have c:=intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=0) cg
  rw [continuousOn_iff_continuous_domRestrict]
  apply c.comp (f:=fun z:(J ×ˢ (univ:Set ℝ))=>(⟨z.val.1,z.property.1⟩,z.val.2))
  exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)

def differential (f:ℝ→ℝ→ℝ) (z:ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℝ :=
  spatialPrimitive (partialTime f) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    f z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem derivative_primitive {J:Set ℝ} (o:IsOpen J) {f:ℝ→ℝ→ℝ}
    (sm:ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ (univ:Set ℝ)))
    {z:ℝ×ℝ} (hz:z∈J ×ˢ (univ:Set ℝ)) :
    HasFDerivAt (spatialPrimitive f) (differential f z) z := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  let A:=spatialPrimitive (partialTime f)
  let B:=Function.uncurry f
  let embed:ℝ→ℝ→L[ℝ]ℝ:=fun a=>(1:ℝ→L[ℝ]ℝ).smulRight a
  have ce:Continuous embed := (show ContDiff ℝ 1 embed from contDiff_const.smulRight contDiff_id).continuous
  have ca:ContinuousOn A Ω:=continuous_primitive (joint_smooth_deriv_time o sm).continuousOn
  have cb:ContinuousOn B Ω:=sm.continuousOn
  have nh:Ω∈𝓝 z:=(o.prod isOpen_univ).mem_nhds hz
  have da:∀ᶠ v:ℝ×ℝ in 𝓝 z,HasFDerivAt (fun t=>spatialPrimitive f (t,v.2)) (embed (A v)) v.1 := by
    filter_upwards [nh] with v hv
    exact (hasDerivAt_intervalIntegral_of_jointC1 o (sm.of_le (by simp)) hv.1).hasFDerivAt
  have db:∀ᶠ v:ℝ×ℝ in 𝓝 z,HasFDerivAt (fun x=>spatialPrimitive f (v.1,x)) (embed (B v)) v.2 := by
    filter_upwards [nh] with v hv
    have c:Continuous (f v.1):=(joint_smooth_space_slice sm hv.1).continuous
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      (c.stronglyMeasurable.stronglyMeasurableAtFilter ..) c.continuousAt).hasFDerivAt
  have h:=hasStrictFDerivAt_uncurry_coprod
    (f:=fun t x=>spatialPrimitive f (t,x)) (f₁:=fun t x=>embed (A (t,x)))
    (f₂:=fun t x=>embed (B (t,x))) da db
    (ce.continuousAt.comp (ca.continuousAt nh)) (ce.continuousAt.comp (cb.continuousAt nh))
  apply h.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change v.1*A z+v.2*B z=A z*v.1+B z*v.2
  ring

/-- Joint smoothness of integration from a fixed parameter value to the
moving spatial parameter, for every jointly smooth scalar field. -/
theorem spatialPrimitive_smooth {J:Set ℝ} (o:IsOpen J) {f:ℝ→ℝ→ℝ}
    (sm:ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ (univ:Set ℝ))) :
    ContDiffOn ℝ ∞ (spatialPrimitive f) (J ×ˢ (univ:Set ℝ)) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact continuous_primitive sm.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (o.prod isOpen_univ)]
    refine ⟨fun z hz=>(derivative_primitive o sm hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have ca:=ih (f:=partialTime f) (joint_smooth_deriv_time o sm)
    have h:ContDiffOn ℝ (k:WithTop ℕ∞) (differential f) (J ×ˢ (univ:Set ℝ)) :=
      (ca.smul contDiffOn_const).add (((contDiffOn_infty.mp sm) k).smul contDiffOn_const)
    exact h.congr (fun z hz=>(derivative_primitive o sm hz).fderiv)

theorem material_arclength_smooth {J:Set ℝ} (D:SmoothPeriodicImmersion J) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>∫x in (0:ℝ)..z.2,speed (D.position z.1) x)
      (J ×ˢ (univ:Set ℝ)) := spatialPrimitive_smooth D.time_open (f:=fun t=>speed (D.position t)) D.speed_joint_smooth

end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.material_arclength_smooth
