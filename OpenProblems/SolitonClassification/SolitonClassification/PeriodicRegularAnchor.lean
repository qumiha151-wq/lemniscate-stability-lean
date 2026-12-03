import SolitonClassification.ClosedCurveScalarFit
import SolitonClassification.EntireCurvatureRigidity

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition

theorem smooth_regular_anchor {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (per : Function.Periodic k L) (pos : 0<L) (non : ∃x y,k x≠k y) :
    ∃s,minor (firstColumn k) (deriv k) s≠0 := by
  by_contra! zero
  let f:=firstColumn k
  let g:=deriv k
  have af : ContDiff ℝ ∞ f := hk.pow 2
  have ag : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp hk).2
  have df:=af.differentiable (by simp)
  have dg:=ag.differentiable (by simp)
  obtain ⟨t,_,top⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pos.le) (hk.continuous.pow 2).continuousOn
  have highest (s : ℝ) : k s^2≤k t^2 := by
    obtain ⟨r,hr,eqn⟩:=per.exists_mem_Ico₀ pos s
    rw [eqn]
    exact top ⟨hr.1,hr.2.le⟩
  obtain ⟨w,hn⟩ : ∃w,k w≠0 := by
    by_contra! z
    obtain ⟨x,y,ne⟩:=non
    exact ne ((z x).trans (z y).symm)
  have kt : k t≠0 := by
    intro z
    have h:=highest w
    rw [z] at h
    exact hn (by nlinarith only [h,sq_nonneg (k w)])
  have loc : IsLocalMax (fun s=>k s^2) t := Eventually.of_forall highest
  have dh:=loc.hasDerivAt_eq_zero (((hk.differentiable (by simp)) t).hasDerivAt.pow 2)
  have gt : g t=0 := by
    norm_num at dh
    exact dh.resolve_left kt
  let E:={s | k s=k t ∧ g s=0}
  have cl : IsClosed E := (isClosed_eq hk.continuous continuous_const).inter
    (isClosed_eq ag.continuous continuous_const)
  have op : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have ks : k s=k t:=hs.1
    have gs : g s=0:=hs.2
    have fn : f s≠0 := pow_ne_zero 2 (ks ▸ kt)
    obtain ⟨x,y,sm,inc⟩:=(af.continuous.continuousAt.eventually_ne fn).exists_Ioo_subset
    let r:=fun z=>g z/f z
    have dr (z) (hz : z∈Ioo x y) : HasDerivAt r 0 z := by
      apply ((dg z).hasDerivAt.div (df z).hasDerivAt (inc hz)).congr_deriv
      have d : f z*deriv g z-deriv f z*g z=0 := zero z
      rw [show deriv g z*f z-g z*deriv f z=0 by linarith only [d],zero_div]
    have gz (z) (hz : z∈Ioo x y) : g z=0 := by
      have e : r z=r s := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
        (fun u hu=>(dr u hu).differentiableAt.differentiableWithinAt) (fun u hu=>(dr u hu).deriv) hz sm
      have ep:=(div_eq_iff (inc hz)).mp e
      simpa only [r,gs,zero_div,zero_mul] using ep
    filter_upwards [isOpen_Ioo.mem_nhds sm] with z hz
    exact ⟨(isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
      (hk.differentiable (by simp)).differentiableOn gz hz sm).trans ks,gz z hz⟩
  have all:=(show IsClopen E from ⟨cl,op⟩).eq_univ ⟨t,rfl,gt⟩
  obtain ⟨x,y,ne⟩:=non
  have fit (s) : s∈E:=all.symm ▸ mem_univ s
  exact ne ((fit x).1.trans (fit y).1.symm)

#print axioms smooth_regular_anchor
end ClosedSimilarity.IntrinsicRecognition
