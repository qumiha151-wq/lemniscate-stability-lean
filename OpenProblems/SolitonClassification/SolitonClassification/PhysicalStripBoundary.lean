import SolitonClassification.MaximalStripBoundary
import SolitonClassification.StripPositiveWidth
import SolitonClassification.PeriodStripClassification

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

theorem widths_iff_stripTrace {k:ℝ→ℝ} {H:ℝ} (hp:0<H) : H∈widths k ↔ StripTrace k H := by
  constructor
  · rintro ⟨_,f,r⟩
    exact ⟨f,r.normal.meromorphicOn,r.axis,r.trace⟩
  · rintro ⟨f,mer,ax,rep⟩
    let g:=toMeromorphicNFOn f (strip H)
    have ng : MeromorphicNFOn g (strip H) := meromorphicNFOn_toMeromorphicNFOn _ _
    have inside (s:ℝ) : (s:ℂ)∈strip H := by simpa [strip] using hp
    have eq (s:ℝ) : g=ᶠ[𝓝 (s:ℂ)] f :=
      ((ng (inside s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (ax s).meromorphicNFAt).mp
        (mer.toMeromorphicNFOn_eq_self_on_nhdsNE (inside s))
    exact ⟨hp,g,⟨ng,fun s=>(analyticAt_congr (eq s)).mpr (ax s),
      fun s=>(eq s).eq_of_nhds.trans (rep s)⟩⟩

/-- A maximal holomorphic strip with a conjugate pair of non-meromorphic
boundary germs, both located in a single real arclength period. -/
def LocatedBoundary (k:ℝ→ℝ) (L C:ℝ) : Prop :=
  ∃(R t:ℝ) (f:ℂ→ℂ),R=sSup (widths k) ∧ 0<R ∧ R<C ∧ t∈Icc 0 L ∧
    Represents k R f ∧ AnalyticOnNhd ℂ f (strip R) ∧
    ∀z:ℂ,z=⟨t,R⟩ ∨ z=⟨t,-R⟩ →
      ¬∃g:ℂ→ℂ,MeromorphicAt g z ∧ g=ᶠ[𝓝[strip R] z] f

theorem profile_located_boundary {a b L C:ℝ} (p:PeriodicSupportProfile a b L) (lp:0<L)
    (no:¬StripTrace p.k C) : LocatedBoundary p.k L C := by
  have smaller {H:ℝ} (h:H∈widths p.k) : H<C := by
    by_contra! le
    obtain ⟨_,f,rep⟩:=h
    have atC:=rep.restrict le
    exact no ⟨f,atC.normal.meromorphicOn,atC.axis,atC.trace⟩
  have bd:BddAbove (widths p.k) := ⟨C,fun _ h=>(smaller h).le⟩
  have ne:=physical_widths_nonempty p lp
  let R:=sSup (widths p.k)
  have att:=maximal_strip_attained ne bd
  obtain ⟨f,t,rf,ht,bad⟩:=maximal_strip_boundary lp p.periodic_k ne bd
  refine ⟨R,t,f,rfl,att.1,smaller att,ht,rf,?_,bad⟩
  intro x hx
  by_contra sing
  obtain ⟨g,mer,ax,eq⟩:=global_of_any_strip_pole p lp rf.normal rf.axis rf.trace hx sing
  exact no ⟨g,mer.meromorphicOn,ax,eq⟩

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

theorem located_boundary_of_not_global (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (no:¬GlobalMeromorphicTrace c.k) :
    LocatedBoundary c.k c.period (34*c.period) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have obstruction:¬StripTrace c.k (34*c.period) :=
    fun h=>no ((c.meromorphic_period_strip_iff_global a b vx vy law).mp h)
  rw [←hk] at obstruction ⊢
  exact profile_located_boundary p c.period_pos obstruction
end ClosedSimilarity.ClosedUnitFrenetCurve

namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip

theorem rotating_located_boundary {P:Seed} (ev:PrimitiveEvolution P) :
    LocatedBoundary P.I.k P.L (34*P.L) := by
  obtain ⟨c,_,_,ck,per,law⟩:=P.exists_frenet_data
  rw [←ck,←per]
  apply c.located_boundary_of_not_global 1 P.b 0 0 law
  rw [ck]
  exact genuinely_rotating_curvature_not_meromorphic ev

theorem exists_two_crossing_located_boundary :
    ∃P:Seed,DoublePointEvolution P ∧ LocatedBoundary P.I.k P.L (34*P.L) := by
  obtain ⟨P,ev⟩:=exists_primitive_two_double_point_evolution
  exact ⟨P,ev,rotating_located_boundary ev.evolution⟩
end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.located_boundary_of_not_global
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_located_boundary
