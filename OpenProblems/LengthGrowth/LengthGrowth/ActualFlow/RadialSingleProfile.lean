import LengthGrowth.ActualFlow.RadialInitialAtlas

noncomputable section
open Set Filter
open scoped ContDiff Topology
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

private def cutAtlas {D:ForwardImmersion} {A:ℝ} {φ:ℝ→ℝ}
    (C:OneSidedPolarAtlas D (Ici 0) (Ioi 0) A φ) (S:ℝ) : ClosedPolarSlab D S A φ where
  interior := {
    angle:=C.interior.angle
    inverse:=C.interior.inverse
    radius:=C.interior.radius
    smooth_angle:=C.interior.smooth_angle.mono (fun _ hz=>⟨hz.1.1,hz.2⟩)
    smooth_inverse:=C.interior.smooth_inverse.mono (fun _ hz=>⟨hz.1.1,hz.2⟩)
    smooth_radius:=C.interior.smooth_radius.mono (fun _ hz=>⟨hz.1.1,hz.2⟩)
    orientation:=fun t ht=>C.interior.orientation t ht.1
    drift:=fun t ht=>C.interior.drift t ht.1
    inverse_drift:=fun t ht=>C.interior.inverse_drift t ht.1
    radius_periodic:=fun t ht=>C.interior.radius_periodic t ht.1
    radius_positive:=fun t ht=>C.interior.radius_positive t ht.1
    left_inverse:=fun t ht=>C.interior.left_inverse t ht.1
    right_inverse:=fun t ht=>C.interior.right_inverse t ht.1
    radial_position:=fun t ht=>C.interior.radial_position t ht.1 }
  start:=C.start
  angle_continuous:=C.angle_continuous.mono (fun _ hz=>⟨hz.1.1,hz.2⟩)
  inverse_continuous:=C.inverse_continuous.mono (fun _ hz=>⟨hz.1.1,hz.2⟩)
  slice_angle:=fun t ht=>C.slice_angle t ht.1
  slice_inverse:=fun t ht=>C.slice_inverse t ht.1
  orientation:=fun t ht=>C.orientation t ht.1
  left:=fun t ht=>C.left t ht.1
  right:=fun t ht=>C.right t ht.1
  radial:=fun t ht=>C.radial t ht.1
  lift:=fun t ht=>C.lift t ht.1
  drift:=fun t ht=>C.drift t ht.1

theorem single_finite_profile {D:ForwardImmersion} (flow:D.IsNormalFEF)
    {R m:ℝ} {h:ℝ→ℝ} (H:InitialPolar D R m h) (C:OneSidedPolarAtlas D (Ici 0) (Ioi 0) (period*m) id)
    {t:ℝ} (ht:0<t) : ∃B:FiniteMaterialChart D m (referenceRadius R) (age R) h t,
      B.h=normalizeRadius C.interior.radius R m :=
  normalized_chart_of_atlas (S:=t+1) H ht (by linarith) (fun _ z=>H.global_transverse flow z.1) (cutAtlas C (t+1))

theorem finite_profile_pde {D:ForwardImmersion} (flow:D.IsNormalFEF) {R m t:ℝ} {h:ℝ→ℝ} (hr:0<R) (hm:0<m)
    (B:FiniteMaterialChart D m (referenceRadius R) (age R) h t) {s x:ℝ} (hs:s∈Ioo 0 (age R t)) :
    HasDerivAt (fun v=>B.h v x) (radialRhs (realJet m (B.h s) 0 x) (realJet m (B.h s) 1 x)
      (realJet m (B.h s) 2 x) (realJet m (B.h s) 3 x) (realJet m (B.h s) 4 x)) s := by
  have zs:=B.native_slab ⟨hs.1,hs.2.le⟩
  obtain ⟨w,hw,eq⟩:=B.reached s hs
  subst s
  have wp:=B.sub hw
  apply local_radial_equation hm B.h (referenceRadius R) (age R) (reference_pos hr _) (B.positive _ zs)
    (age_derivative hr wp) (reference_derivative hr wp) (joint_smooth_space_slice B.smooth zs) _
    (material_radius_motion D flow B.io B.sub hm B.chart B.h _ _ B.radial hw)
  intro y
  exact ((joint_smooth_time_slice B.smooth y).contDiffAt (B.jo.mem_nhds zs)).differentiableAt (by simp)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.single_finite_profile
