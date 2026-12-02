import SolitonClassification.ContinuationAtlas
import SolitonClassification.ContinuationFillAtlas
import SolitonClassification.ContinuationRealTrace

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature

theorem FinitePowerAtlas.global_germ {A:GermFamily} {B:Set ℂ} {a b:ℝ}
    (T:FinitePowerAtlas A B a b) (ap:0<a) {x:ℂ} (ordinary:x∉B) {f:ℂ→ℂ}
    (ad:A.admits x f) : ∃G:ℂ→ℂ,(∀z,MeromorphicNFAt G z) ∧ G=ᶠ[𝓝 x] f :=
  (A.fill B).global_representative (T.uniform_disks ap) ((A.fill_ordinary ordinary f).mpr ad)

theorem FinitePowerAtlas.real_trace {A:GermFamily} {B:Set ℂ} {a b:ℝ}
    (T:FinitePowerAtlas A B a b) (ap:0<a) {k:ℝ→ℝ} (ak:∀t,AnalyticAt ℝ k t)
    {t₀:ℝ} (ordinary:(t₀:ℂ)∉B) {f:ℂ→ℂ} (ad:A.admits (t₀:ℂ) f)
    (initial:(fun t:ℝ=>f (t:ℂ))=ᶠ[𝓝 t₀] fun t=>(k t:ℂ)) : GlobalMeromorphicTrace k := by
  obtain ⟨G,nf,eg⟩ := T.global_germ ap ordinary ad
  have near : (fun t:ℝ=>G (t:ℂ))=ᶠ[𝓝 t₀] (fun t=>(f (t:ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually eg
  obtain ⟨reg,agree⟩ := trace_from_one_germ nf ak (near.trans initial)
  exact ⟨G,fun z=>(nf z).meromorphicAt,reg,agree⟩

end ClosedSimilarity.CurvatureContinuation

namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureContinuation

theorem finite_power_atlas_circle_or_bernoulli (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {A:GermFamily} {B:Set ℂ} (T:FinitePowerAtlas A B a b)
    (ak:∀t,AnalyticAt ℝ c.k t) {t₀:ℝ} (ordinary:(t₀:ℂ)∉B) {f:ℂ→ℂ}
    (ad:A.admits (t₀:ℂ) f) (initial:(fun t:ℝ=>f (t:ℂ))=ᶠ[𝓝 t₀] fun t=>(c.k t:ℂ)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  obtain ⟨p,_⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  exact c.meromorphic_curvature_circle_or_bernoulli a b vx vy law
    (T.real_trace (p.dilation_pos c.period_pos) ak ordinary ad initial)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.finite_power_atlas_circle_or_bernoulli
