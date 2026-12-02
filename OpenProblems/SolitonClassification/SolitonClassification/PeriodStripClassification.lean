import SolitonClassification.AnyStripPole
import SolitonClassification.TwoCrossingFiniteStrip

noncomputable section
open Complex Set Filter
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

/-- The same width of 34 periods suffices for the holomorphic and meromorphic
tests. For the latter, a pole may occur anywhere in the strip. -/
theorem meromorphic_period_strip_iff_global (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) : StripTrace c.k (34*c.period) ↔ GlobalMeromorphicTrace c.k := by
  refine ⟨?_,fun ⟨f,m,ax,rep⟩=>⟨f,m.meromorphicOn,ax,rep⟩⟩
  intro extn
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have ep : StripTrace p.k (34*c.period) := hk ▸ extn
  obtain ⟨f,af,rep⟩|globalCurvature:=strip_holomorphic_or_global p c.period_pos
    (mul_pos (by norm_num) c.period_pos) ep
  · obtain ⟨K,_,_,_,_,flat,_⟩:=c.finite_holomorphic_strip_circle a b vx vy law af (hk ▸ rep)
    exact ⟨fun _=>(K:ℂ),fun _=>analyticAt_const.meromorphicAt,fun _=>analyticAt_const,fun s=>by rw [flat]⟩
  · exact hk ▸ globalCurvature

theorem meromorphic_period_strip_classification (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (extn:StripTrace c.k (34*c.period)) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) :=
  c.meromorphic_curvature_circle_or_bernoulli a b vx vy law
    ((c.meromorphic_period_strip_iff_global a b vx vy law).mp extn)

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip
theorem rotating_no_meromorphic_period_strip {P:Seed} (ev:PrimitiveEvolution P) :
    ¬StripTrace P.I.k (34*P.L) := by
  obtain ⟨c,_,_,ck,per,law⟩:=P.exists_frenet_data
  rw [←ck,←per]
  intro e
  have globalCurvature:=(c.meromorphic_period_strip_iff_global 1 P.b 0 0 law).mp e
  exact genuinely_rotating_curvature_not_meromorphic ev (ck ▸ globalCurvature)

end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.meromorphic_period_strip_classification
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.rotating_no_meromorphic_period_strip
