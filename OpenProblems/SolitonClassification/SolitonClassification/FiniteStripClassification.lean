import SolitonClassification.StripHolomorphicRigidity
import SolitonClassification.StripPolePeriod
import SolitonClassification.StripResidual

noncomputable section
open Complex Filter Set
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

/-- Single-valued meromorphic extension of the physical real arclength
curvature on an open horizontal strip of a specified half-width. -/
def StripTrace (k:ℝ→ℝ) (H:ℝ) : Prop :=
  ∃f:ℂ→ℂ, MeromorphicOn f (strip H) ∧ (∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) ∧
    ∀s:ℝ,f (s:ℂ)=(k s:ℂ)

/-- One finite strip suffices for the global single-valued classification. -/
theorem finite_strip_iff_global {a b:ℝ} (c:ClosedUnitFrenetCurve)
    (p:PeriodicSupportProfile a b c.period) (hk:p.k=c.k) :
    StripTrace p.k (68*c.period) ↔ GlobalMeromorphicTrace p.k := by
  refine ⟨?_,?_⟩
  · rintro ⟨f,mer,reg,rep⟩
    let H:=68*c.period
    have hH : 0<H := mul_pos (by norm_num) c.period_pos
    let F:=toMeromorphicNFOn f (strip H)
    have nf : MeromorphicNFOn F (strip H) := meromorphicNFOn_toMeromorphicNFOn _ _
    have ax (s:ℝ) : (s:ℂ)∈strip H := by simpa [strip] using hH
    have germs (s:ℝ) : F=ᶠ[𝓝 (s:ℂ)] f :=
      ((nf (ax s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (reg s).meromorphicNFAt).mp
        (mer.toMeromorphicNFOn_eq_self_on_nhdsNE (ax s))
    have axis (s:ℝ) := (analyticAt_congr (germs s)).mpr (reg s)
    have repF (s:ℝ) := (germs s).eq_of_nhds.trans (rep s)
    by_cases holo : AnalyticOnNhd ℂ F (strip (34*c.period))
    · have sub : strip (34*c.period) ⊆ strip H := by
        intro z hz
        change |z.im|<34*c.period at hz
        change |z.im|<68*c.period
        linarith [c.period_pos]
      obtain ⟨K,flat⟩:=holomorphic_strip_constant c p hk holo repF (fun z hz=>
        strip_residual_eq_zero p hH nf.meromorphicOn axis repF (sub hz) (holo z hz))
      exact ⟨fun _=>(K:ℂ),fun _=>analyticAt_const.meromorphicAt,fun _=>analyticAt_const,fun s=>by rw [flat]⟩
    · change ¬∀z∈strip (34*c.period),AnalyticAt ℂ F z at holo
      push Not at holo
      obtain ⟨z,hz,sing⟩:=holo
      change |z.im|<34*c.period at hz
      have hzi : z∈strip H := by change |z.im|<68*c.period;linarith [c.period_pos]
      exact global_trace_of_strip_pole (p.dilation_pos c.period_pos) nf axis repF sing
        (show 2*|z.im|<68*c.period by linarith only [hz])
        (strip_residual_germ p hH nf.meromorphicOn axis repF hzi)
  · rintro ⟨f,mer,reg,rep⟩
    exact ⟨f,mer.meromorphicOn,reg,rep⟩

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

/-- The wide holomorphic strip criterion, stated directly for the position
of the physical immersion with its untranslated similarity law. -/
theorem finite_holomorphic_strip_circle (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {f:ℂ→ℂ} (af:AnalyticOnNhd ℂ f (strip (34*c.period)))
    (rep:∀s:ℝ,f (s:ℂ)=(c.k s:ℂ)) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have hH : 0<34*c.period := mul_pos (by norm_num) c.period_pos
  have axis (s:ℝ) : AnalyticAt ℂ f (s:ℂ) := af _ (by simpa [strip] using hH)
  have repP (s:ℝ) : f (s:ℂ)=(p.k s:ℂ) := by rw [hk];exact rep s
  have mer : MeromorphicOn f (strip (34*c.period)) := fun z hz=>(af z hz).meromorphicAt
  obtain ⟨K,flat⟩:=holomorphic_strip_constant c p hk af repP (fun z hz=>
    strip_residual_eq_zero p hH mer axis repP hz (af z hz))
  have nz : K≠0 := by
    intro eq
    have pos:=p.bending_pos_of_period c.period_pos
    simp [PeriodicSupportProfile.bending,flat,eq] at pos
  rw [hk] at flat
  obtain ⟨O,Z,zn,param⟩:=c.low_bending_circle_parametrization K nz flat
  exact ⟨K,O,Z,nz,zn,flat,param⟩

/-- Uniform finite-strip version of the meromorphic geometric classification.
The conclusion describes the immersion up to its actual covering multiplicity. -/
theorem finite_strip_circle_or_bernoulli (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (extn:StripTrace c.k (68*c.period)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have g:=(finite_strip_iff_global c p hk).mp (hk ▸ extn)
  exact c.meromorphic_curvature_circle_or_bernoulli a b vx vy law (hk ▸ g)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.CurvatureStrip.finite_strip_iff_global
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.finite_holomorphic_strip_circle
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.finite_strip_circle_or_bernoulli
