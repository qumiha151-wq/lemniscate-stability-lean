import LengthGrowth.ActualFlow.RadialInitialAtlas

noncomputable section
open Set
open scoped ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

theorem InitialPolar.length_error {D:ForwardImmersion} (flow:D.IsNormalFEF)
    {R m:ℝ} {h:ℝ→ℝ} (H:InitialPolar D R m h) {t:ℝ} (ht:0<t) :
    |materialLength (D.position t) D.period / referenceRadius R t-period*m|
      ≤ period*m*moment m 1 (complexify h) := by
  have hm:=H.multiplicity_pos
  have p:=reference_pos H.scale_pos t
  obtain ⟨C⟩:=normalized_finite_chart (S:=t+1) H ht (by linarith)
    (fun _ z=>H.global_transverse flow z.1)
  have small:=trapped_finite_material_chart D flow hm (fun _ _=>reference_pos H.scale_pos _)
    (fun _ e=>age_derivative H.scale_pos e) (fun _ e=>reference_derivative H.scale_pos e) H.small C
  let r:=fun y=>1+C.h (age R t) (y/m)
  have hj:=C.native_slab (show age R t∈Ioc 0 (age R t) from ⟨C.end_pos,le_rfl⟩)
  have s:=joint_smooth_space_slice C.smooth hj
  have sr:ContDiff ℝ ∞ r:=contDiff_const.add (s.comp (contDiff_id.div_const m))
  have estimate:=polar_length_error (mul_pos period_pos hm).le
    (fun u=>(sr.differentiable (by simp) u).hasDerivAt)
    (contDiff_infty_iff_deriv.mp sr).2.continuous (fun y _=>by
      change |1+C.h (age R t) (y/m)-1|+|deriv r y|≤_
      simpa only [add_sub_cancel_left] using
        (physical_slope_from_moment hm _ s (C.per _ hj) y).trans small)
  have eq:=C.chart.polar_length_eq (positiveWindow D C.io C.sub) (mul_pos period_pos hm) C.end_mem
  have scale:polarPosition (C.chart.radius t)=scalePosition (referenceRadius R t) (polarPosition r) := by
    funext y
    simp only [polarPosition,scalePosition,C.radial t C.end_mem,r,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  change materialLength (polarPosition (C.chart.radius t)) _=materialLength (D.position t) D.period at eq
  rw [←eq,scale,scalePosition_materialLength p,mul_div_cancel_left₀ _ p.ne']
  exact estimate

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.InitialPolar.length_error
