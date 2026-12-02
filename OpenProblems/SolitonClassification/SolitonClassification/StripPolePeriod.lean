import SolitonClassification.StripPoleSymmetry
import SolitonClassification.StripTranslateExtension

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

/-- A pole strictly inside the central half of a real-symmetric meromorphic
stress strip yields a vertical period and a meromorphic extension of every
germ on the original strip. -/
theorem strip_pole_extension {H a b:ℝ} {k:ℝ→ℝ} {x:ℂ} {f:ℂ→ℂ}
    (ap : 0<a) (nf : MeromorphicNFOn f (strip H))
    (axis : ∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) (trace : ∀s:ℝ,f (s:ℂ)=(k s:ℂ))
    (sing : ¬AnalyticAt ℂ f x) (inside : 2*|x.im|<H)
    (law : ordinaryResidual a b f =ᶠ[𝓝[≠] x] fun _=>0) :
    ∃F:ℂ→ℂ,Meromorphic F ∧ Function.Periodic F (poleStep x) ∧ ∀z∈strip H,F=ᶠ[𝓝 z] f := by
  have hp : 0<H := by linarith [abs_nonneg x.im]
  have hx : x∈strip H := by change |x.im|<H;linarith [abs_nonneg x.im]
  have im : x.im≠0 := by
    intro eq
    have h : (x.re:ℂ)=x := Complex.ext (by simp) (by simp [eq])
    exact sing (h ▸ axis x.re)
  have nv : (poleStep x).im≠0 := by rw [poleStep_im];exact mul_ne_zero (by norm_num) im
  apply periodic_strip_extension nv _ nf.meromorphicOn
    (strip_pole_step ap hp nf hx sing (by simpa using axis 0) trace law)
  rw [poleStep_im,abs_mul]
  norm_num
  linarith

theorem global_trace_of_strip_pole {H a b:ℝ} {k:ℝ→ℝ} {x:ℂ} {f:ℂ→ℂ}
    (ap : 0<a) (nf : MeromorphicNFOn f (strip H))
    (axis : ∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) (trace : ∀s:ℝ,f (s:ℂ)=(k s:ℂ))
    (sing : ¬AnalyticAt ℂ f x) (inside : 2*|x.im|<H)
    (law : ordinaryResidual a b f =ᶠ[𝓝[≠] x] fun _=>0) :
    GlobalMeromorphicTrace k := by
  obtain ⟨F,mf,_,matchStrip⟩:=strip_pole_extension ap nf axis trace sing inside law
  have hp : 0<H := by linarith [abs_nonneg x.im]
  have eq (s:ℝ) := matchStrip (s:ℂ) (by simpa [strip] using hp)
  exact ⟨F,mf,fun s=>(analyticAt_congr (eq s)).mpr (axis s),
    fun s=>(eq s).eq_of_nhds.trans (trace s)⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.global_trace_of_strip_pole
