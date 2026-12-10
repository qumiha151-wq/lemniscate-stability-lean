import LengthGrowth.ActualFlow.RadialSingleProfile
import LengthGrowth.ActualFlow.RadialPositiveRestart

noncomputable section
open Set Filter
open scoped ContDiff Topology
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

/-- Sharp length asymptotic of the physical immersion from the raw initial
radial profile. All positive-time conditions follow from the normal flow. -/
theorem InitialPolar.sharp_length {D:ForwardImmersion} (flow:D.IsNormalFEF)
    {R m:ℝ} {h:ℝ→ℝ} (H:InitialPolar D R m h) :
    Tendsto (fun t=>materialLength (D.position t) D.period ^4/t) atTop (𝓝 (2*(period*m)^4)) := by
  have hm:=H.multiplicity_pos
  have rr:=H.scale_pos
  obtain ⟨C⟩:=H.global_atlas flow
  let f:=normalizeRadius C.interior.radius R m
  have window s (hs:0<s) : ∃t:ℝ,∃B:FiniteMaterialChart D m (referenceRadius R) (age R) h t,
      B.h=f ∧ s∈Ioo 0 (age R t) := by
    let t:=fromAge R (s+1)
    have pt:0<t:=fromAge_pos rr (by linarith)
    obtain ⟨B,same⟩:=single_finite_profile flow H C pt
    exact ⟨t,B,same,hs,by change s<age R (fromAge R (s+1));rw [age_fromAge rr];linarith⟩
  have info s (hs:0<s) : (∀x,ContDiffAt ℝ ∞ (Function.uncurry f) (s,x)) ∧
      Function.Periodic (f s) period ∧ (∀x,0<1+f s x) ∧
      (∀x,HasDerivAt (fun u=>f u x) (radialRhs (realJet m (f s) 0 x) (realJet m (f s) 1 x)
        (realJet m (f s) 2 x) (realJet m (f s) 3 x) (realJet m (f s) 4 x)) s) := by
    obtain ⟨t,B,same,ins⟩:=window s hs
    rw [←same]
    have j:=B.native_slab ⟨hs,ins.2.le⟩
    exact ⟨fun x=>B.smooth.contDiffAt ((B.jo.prod isOpen_univ).mem_nhds ⟨j,mem_univ x⟩),
      B.per s j,B.positive s j,fun _=>finite_profile_pde flow rr hm B ins⟩
  have small:moment m 1 (complexify (f 1))<basinRadius:=by
    have t:=fromAge_pos rr (show (0:ℝ)<1 by norm_num)
    obtain ⟨B,same⟩:=single_finite_profile flow H C t
    have z:=trapped_finite_material_chart D flow hm (fun _ _=>reference_pos rr _)
      (fun _ e=>age_derivative rr e) (fun _ e=>reference_derivative rr e) H.small B
    simpa only [age_fromAge rr,same,f] using z.trans_lt H.small
  have result:=positive_time_length hm f (fun z hz=>((info _ hz.1).1 z.2).contDiffWithinAt)
    (fun s hs=>(info s hs).2.1) (fun s hs=>(info s hs).2.2.1)
    (fun s hs x _=>(info s hs).2.2.2 x) small (referenceRadius R) (age R) (reference_pos rr)
    (fun _ ht=>reference_fourth rr ht.le) (age_atTop rr)
  apply result.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have eq:=C.interior.polar_length_eq D.interior (mul_pos period_pos hm) ht
  have rad:scalePosition (referenceRadius R t) (polarPosition (fun y=>1+f (age R t) (y/m)))=
      polarPosition (C.interior.radius t) := by
    funext y
    have q:referenceRadius R t*(1+f (age R t) (y/m))=C.interior.radius t y:=by
      change referenceRadius R t*(1+(-1+C.interior.radius (fromAge R (age R t)) (m*(y/m))/referenceRadius R t))=_
      rw [fromAge_age rr ht.le,show m*(y/m)=y by field_simp [hm.ne']]
      field_simp [(reference_pos rr t).ne']
      ring
    simp only [scalePosition,polarPosition,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,q]
  rw [rad,eq]
  rfl

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.InitialPolar.sharp_length
