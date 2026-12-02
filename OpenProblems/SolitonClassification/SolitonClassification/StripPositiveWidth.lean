import SolitonClassification.StripBoundaryCharts
import SolitonClassification.EntireIntegralCircle

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open ComplexStress CurvatureContinuation

private theorem physical_uniform_bound {a b L:ℝ} (p:PeriodicSupportProfile a b L) (lp:0<L) :
    ∃B:ℝ,0≤B ∧ ∀s,‖physicalState p s‖≤B := by
  have ct : Continuous (physicalState p) :=
    continuous_iff_continuousAt.mpr (fun t=>(physical_state_deriv p t).continuousAt)
  obtain ⟨s,_,mx⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lp.le) ct.norm.continuousOn
  refine ⟨‖physicalState p s‖,norm_nonneg _,?_⟩
  have per : Function.Periodic (physicalState p) L := by
    intro x
    simp only [physicalState,p.periodic_k x,p.periodic_v x,p.periodic_p x,p.periodic_q x]
  intro x
  obtain ⟨n,hn,_⟩:=existsUnique_add_zsmul_mem_Ico lp x 0
  have ok : x+n • L∈Icc 0 L := ⟨hn.1,by simpa using hn.2.le⟩
  exact (per.zsmul n x) ▸ mx ok

private theorem physical_boxes {a b L:ℝ} (p:PeriodicSupportProfile a b L) (lp:0<L) :
    ∃d:ℝ,0<d ∧ ∀s:ℝ,∃g:ℂ→ℂ,AnalyticOnNhd ℂ g (box s 0 d) ∧
      ∀t:ℝ,(t:ℂ)∈box s 0 d → g (t:ℂ)=(p.k t:ℂ) := by
  obtain ⟨B,bp,bound⟩:=physical_uniform_bound p lp
  obtain ⟨r,rp,charts⟩:=stress_uniform_existence a b B bp
  refine ⟨r/3,by positivity,?_⟩
  intro s
  obtain ⟨Y,hY,sol⟩:=charts s (physicalState p s) (bound s)
  let g:=fun z=>Y z 0
  have inside {z:ℂ} (hz:z∈box s 0 (r/3)) : z∈ball (s:ℂ) r := by
    rw [mem_ball,dist_eq_norm]
    have norm:=norm_le_abs_re_add_abs_im (z-(s:ℂ))
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at norm
    have h₁:=hz.1
    have h₂:=hz.2
    change |z.im-0|<r/3 at h₂
    rw [sub_zero] at h₂
    linarith
  have an : AnalyticOnNhd ℂ g (ball (s:ℂ) r) := fun z hz=>(analyticAt_pi_iff.mp (sol.analytic z hz)) 0
  have along : AnalyticOnNhd ℝ (fun t:ℝ=>g (t:ℂ)) (ball s r) := by
    intro t ht
    have hit : (t:ℂ)∈ball (s:ℂ) r := by simpa only [mem_ball,isometry_ofReal.dist_eq] using ht
    exact (an _ hit).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  have near : ∀ᶠ z in 𝓝 (s:ℂ),z∈ball (s:ℂ) r := ball_mem_nhds _ rp
  have trace : (fun t:ℝ=>g (t:ℂ))=ᶠ[𝓝 s] (fun t:ℝ=>(p.k t:ℂ)) :=
    (physical_germ p (near.mono (fun z hz=>sol.derivative z hz)) hY).mono (fun _ e=>congrFun e 0)
  have eq:=along.eqOn_of_preconnected_of_eventuallyEq
    (fun t _=>physical_real_analytic p (stress_uniform_existence a b) t)
    isPreconnected_ball (mem_ball_self rp) trace
  refine ⟨g,fun z hz=>an _ (inside hz),fun t ht=>eq ?_⟩
  simpa only [mem_ball,isometry_ofReal.dist_eq] using inside ht

/-- Compactness of a real stress period gives a positive uniform complex
radius; the actual stress charts glue on a horizontal strip. -/
theorem physical_widths_nonempty {a b L:ℝ} (p:PeriodicSupportProfile a b L) (lp:0<L) :
    (widths p.k).Nonempty := by
  classical
  obtain ⟨d,dp,charts⟩:=physical_boxes p lp
  choose g an eq using charts
  have own {z:ℂ} (hz:z∈strip d) : z∈box z.re 0 d :=
    ⟨by simpa using dp,by simpa [strip] using hz⟩
  have comp {c e:ℝ} {z:ℂ} (hc:z∈box c 0 d) (he:z∈box e 0 d) : g c z=g e z := by
    let w:ℂ:=(z.re:ℂ)
    have wc : w∈box c 0 d:=⟨hc.1,by simpa [w] using dp⟩
    have we : w∈box e 0 d:=⟨he.1,by simpa [w] using dp⟩
    have eq0 : g c=ᶠ[𝓝 w] g e := by
      apply ((an c w wc).frequently_eq_iff_eventually_eq (an e w we)).mp
      by_contra! no
      have near : ∀ᶠ u in 𝓝 w,u∈box c 0 d∩box e 0 d :=
        ((box_open c 0 d).inter (box_open e 0 d)).mem_nhds ⟨wc,we⟩
      obtain ⟨t,neq,inc⟩:=((real_axis_punctured z.re).eventually
        (no.and (near.filter_mono nhdsWithin_le_nhds))).exists
      exact neq ((eq c t inc.1).trans (eq e t inc.2).symm)
    exact normalized_identity_on ((box_convex c 0 d).inter (box_convex e 0 d)).isPreconnected
      (fun u hu=>(an c u hu.1).meromorphicNFAt) (fun u hu=>(an e u hu.2).meromorphicNFAt)
      ⟨wc,we⟩ eq0 ⟨hc,he⟩
  let F (z:ℂ):=g z.re z
  have hol : AnalyticOnNhd ℂ F (strip d) := by
    intro z hz
    have near : ∀ᶠ u in 𝓝 z,u∈box z.re 0 d∩strip d :=
      ((box_open z.re 0 d).inter (isOpen_strip d)).mem_nhds ⟨own hz,hz⟩
    exact (analyticAt_congr (near.mono (fun u h=>comp (own h.2) h.1))).mpr (an _ _ (own hz))
  have axis (t:ℝ) : (t:ℂ)∈strip d := by simpa [strip] using dp
  exact ⟨d,dp,F,⟨fun z hz=>(hol z hz).meromorphicNFAt,fun t=>hol _ (axis t),
    fun t=>eq t t (own (axis t))⟩⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.physical_widths_nonempty
