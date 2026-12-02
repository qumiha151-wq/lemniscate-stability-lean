import SolitonClassification.BoundaryPowerCover
import SolitonClassification.TwoPeriodHolomorphic
import SolitonClassification.PhysicalStripBoundary

noncomputable section
open Complex Set
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

/-- Holomorphy on a symmetric strip of half-width twice a full arclength
period forces a covered circle, even for a rotating similarity law. -/
theorem holomorphic_two_periods_circle (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {f:ℂ→ℂ} (af:AnalyticOnNhd ℂ f (strip (2*c.period)))
    (rep:∀s:ℝ,f (s:ℂ)=(c.k s:ℂ)) :
    ∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨K,flat⟩:=holomorphic_two_periods_constant c p hk af (hk ▸ rep)
  have nz : K≠0 := by
    intro eq
    have pos:=p.bending_pos_of_period c.period_pos
    simp [PeriodicSupportProfile.bending,flat,eq] at pos
  rw [hk] at flat
  obtain ⟨O,Z,zn,param⟩:=c.low_bending_circle_parametrization K nz flat
  exact ⟨K,O,Z,nz,zn,flat,param⟩

theorem two_periods_iff_global (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) : StripTrace c.k (2*c.period) ↔ GlobalMeromorphicTrace c.k := by
  refine ⟨?_,fun ⟨f,m,ax,rep⟩=>⟨f,m.meromorphicOn,ax,rep⟩⟩
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  intro extn
  obtain ⟨f,af,rep⟩|mg:=strip_holomorphic_or_global p c.period_pos
    (mul_pos (by norm_num) c.period_pos) (hk ▸ extn)
  · obtain ⟨K,_,_,_,_,flat,_⟩:=c.holomorphic_two_periods_circle a b vx vy law af (hk ▸ rep)
    exact ⟨fun _=>(K:ℂ),fun _=>analyticAt_const.meromorphicAt,fun _=>analyticAt_const,fun s=>by rw [flat]⟩
  · exact hk ▸ mg

theorem meromorphic_two_periods_circle_or_bernoulli (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (extn:StripTrace c.k (2*c.period)) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) :=
  c.meromorphic_curvature_circle_or_bernoulli a b vx vy law
    ((c.two_periods_iff_global a b vx vy law).mp extn)

theorem located_boundary_two_periods (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (no:¬GlobalMeromorphicTrace c.k) :
    LocatedBoundary c.k c.period (2*c.period) := by
  have obstruction:¬StripTrace c.k (2*c.period) := fun h=>no ((c.two_periods_iff_global a b vx vy law).mp h)
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  rw [←hk] at obstruction ⊢
  exact profile_located_boundary p c.period_pos obstruction

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace ClosedSimilarity.CurvatureStrip
open Filter
open scoped Topology

theorem LocatedBoundary.no_finite_power {k:ℝ→ℝ} {L C a b:ℝ} (loc:LocatedBoundary k L C) (ap:0<a) :
    ∃(R t:ℝ) (f:ℂ→ℂ),R=sSup (widths k) ∧ 0<R ∧ R<C ∧ t∈Icc 0 L ∧
      Represents k R f ∧ AnalyticOnNhd ℂ f (strip R) ∧
      ∀z:ℂ,z=⟨t,R⟩ ∨ z=⟨t,-R⟩ → ¬CompatiblePowerCover a b (strip R) z f := by
  obtain ⟨R,t,f,eq,rp,ub,ht,rep,af,bad⟩:=loc
  refine ⟨R,t,f,eq,rp,ub,ht,rep,af,fun z hz cover=>bad z hz (cover.meromorphic_germ ap ?_)⟩
  rcases hz with rfl|rfl <;> simp [strip,abs_of_pos rp]

end ClosedSimilarity.CurvatureStrip
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip

theorem two_crossing_two_period_boundary {P:Seed} (ev:PrimitiveEvolution P) :
    LocatedBoundary P.I.k P.L (2*P.L) := by
  obtain ⟨c,_,_,ck,per,law⟩:=P.exists_frenet_data
  rw [←ck,←per]
  apply c.located_boundary_two_periods 1 P.b 0 0 law
  rw [ck]
  exact genuinely_rotating_curvature_not_meromorphic ev

theorem exists_two_crossing_obstructed_power_cover :
    ∃(P:Seed) (R t:ℝ) (f:ℂ→ℂ),DoublePointEvolution P ∧ R=sSup (widths P.I.k) ∧
      0<R ∧ R<2*P.L ∧ t∈Icc 0 P.L ∧ Represents P.I.k R f ∧ AnalyticOnNhd ℂ f (strip R) ∧
      ∀z:ℂ,z=⟨t,R⟩ ∨ z=⟨t,-R⟩ → ¬CompatiblePowerCover 1 P.b (strip R) z f := by
  obtain ⟨P,ev⟩:=exists_primitive_two_double_point_evolution
  obtain ⟨R,t,f,eq,rp,ub,ht,rep,af,bad⟩:=(two_crossing_two_period_boundary ev.evolution).no_finite_power
    (b:=P.b) (by norm_num : (0:ℝ)<1)
  exact ⟨P,R,t,f,ev,eq,rp,ub,ht,rep,af,bad⟩
end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.meromorphic_two_periods_circle_or_bernoulli
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_obstructed_power_cover
