import SolitonClassification.StripReflectionExtension
import SolitonClassification.FiniteStripClassification

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

/-- A single pole anywhere in a meromorphic strip containing the physical
real axis suffices for a global single-valued meromorphic continuation. -/
theorem global_of_any_strip_pole {a b L H:ℝ} (p:PeriodicSupportProfile a b L)
    (lp:0<L) {f:ℂ→ℂ} (nf:MeromorphicNFOn f (strip H))
    (axis:∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) (rep:∀s:ℝ,f (s:ℂ)=(p.k s:ℂ))
    {x:ℂ} (hx:x∈strip H) (sing:¬AnalyticAt ℂ f x) :
    GlobalMeromorphicTrace p.k := by
  have hp : 0<H := (abs_nonneg x.im).trans_lt hx
  have law:=strip_residual_germ p hp nf.meromorphicOn axis rep hx
  obtain ⟨F,mF,agree⟩:=enlarge_strip_at_pole (p.dilation_pos lp) nf hx sing
    (by simpa using axis 0) rep law
  let W:=H+2*|x.im|
  let G:=toMeromorphicNFOn F (strip W)
  have ng : MeromorphicNFOn G (strip W) := meromorphicNFOn_toMeromorphicNFOn _ _
  have inc : strip H ⊆ strip W := by
    intro z hz
    change |z.im|<H at hz
    change |z.im|<H+2*|x.im|
    linarith [abs_nonneg x.im]
  have matchF (z:ℂ) (hz:z∈strip H) : G=ᶠ[𝓝 z] f := by
    apply ((ng (inc hz)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (nf hz)).mp
    exact (mF.toMeromorphicNFOn_eq_self_on_nhdsNE (inc hz)).trans ((agree z hz).filter_mono nhdsWithin_le_nhds)
  have real (s:ℝ) := matchF (s:ℂ) (by simpa [strip] using hp)
  have ag (s:ℝ) := (analyticAt_congr (real s)).mpr (axis s)
  have rg (s:ℝ) := (real s).eq_of_nhds.trans (rep s)
  have sg : ¬AnalyticAt ℂ G x := fun h=>sing ((analyticAt_congr (matchF x hx)).mp h)
  have wp : 0<W := by dsimp [W];linarith [abs_nonneg x.im]
  exact global_trace_of_strip_pole (p.dilation_pos lp) ng ag rg sg (by dsimp [W];linarith)
    (strip_residual_germ p wp ng.meromorphicOn ag rg (inc hx))

/-- For profiles outside the globally meromorphic family, every normalized
single-valued extension strip is free of poles throughout the strip. -/
theorem strip_holomorphic_or_global {a b L H:ℝ} (p:PeriodicSupportProfile a b L)
    (lp:0<L) (hp:0<H) (extn:StripTrace p.k H) :
    (∃f:ℂ→ℂ,AnalyticOnNhd ℂ f (strip H) ∧ ∀s:ℝ,f (s:ℂ)=(p.k s:ℂ)) ∨
      GlobalMeromorphicTrace p.k := by
  obtain ⟨f,m,axis,rep⟩:=extn
  let g:=toMeromorphicNFOn f (strip H)
  have ng : MeromorphicNFOn g (strip H) := meromorphicNFOn_toMeromorphicNFOn _ _
  have ax (s:ℝ) : (s:ℂ)∈strip H := by simpa [strip] using hp
  have near (s:ℝ) : g=ᶠ[𝓝 (s:ℂ)] f :=
    ((ng (ax s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (axis s).meromorphicNFAt).mp
      (m.toMeromorphicNFOn_eq_self_on_nhdsNE (ax s))
  have ra (s:ℝ) := (analyticAt_congr (near s)).mpr (axis s)
  have rg (s:ℝ) := (near s).eq_of_nhds.trans (rep s)
  by_cases reg : AnalyticOnNhd ℂ g (strip H)
  · exact Or.inl ⟨g,reg,rg⟩
  · change ¬∀z∈strip H,AnalyticAt ℂ g z at reg
    push Not at reg
    obtain ⟨x,hx,sing⟩:=reg
    exact Or.inr (global_of_any_strip_pole p lp ng ra rg hx sing)

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.global_of_any_strip_pole
#print axioms ClosedSimilarity.CurvatureStrip.strip_holomorphic_or_global
