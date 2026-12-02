import SolitonClassification.SingleTaylorDiskCircle
import SolitonClassification.StripTaylorGrowth

noncomputable section
open Complex Filter Set
open scoped Topology ENNReal
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

/-- For every nonconstant closed similarity profile, the real Taylor
coefficients of curvature have a strictly positive universal lower
root-growth rate at every real arclength. -/
theorem nonconstant_real_jet_growth (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (nonconstant:¬∃K:ℝ,∀s,c.k s=K) (t:ℝ) :
    (periodDiskRadius c.period)⁻¹ <
      limsup (fun n:ℕ=>|iteratedDeriv n c.k t/(n.factorial:ℝ)|^(1/(n:ℝ))) atTop := by
  let P:=realTaylorSeries c.k t
  have short : P.radius<ENNReal.ofReal (periodDiskRadius c.period) := by
    by_contra! le
    obtain ⟨K,_,_,_,_,flat,_⟩:=c.single_real_taylor_disk_circle a b vx vy t law le
    exact nonconstant ⟨K,flat⟩
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨_,_,f,rf⟩:=physical_widths_nonempty p c.period_pos
  obtain ⟨r,hr⟩:=realTaylor_germ (show Represents c.k _ f from hk ▸ rf) t
  have pos : 0<P.radius := hr.r_pos.trans_le hr.r_le
  have finite : P.radius≠⊤ := (short.trans_le le_top).ne
  have hp : 0<P.radius.toReal := ENNReal.toReal_pos pos.ne' finite
  have eq : P.radius=ENNReal.ofReal P.radius.toReal := (ENNReal.ofReal_toReal finite).symm
  have s : P.radius.toReal<periodDiskRadius c.period := by
    have lt:ENNReal.ofReal P.radius.toReal<ENNReal.ofReal (periodDiskRadius c.period) := eq ▸ short
    exact (ENNReal.ofReal_lt_ofReal_iff (periodDiskRadius_pos c.period_pos)).mp lt
  rw [real_taylor_growth hp eq]
  exact (inv_lt_inv₀ (periodDiskRadius_pos c.period_pos) hp).mpr s

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

/-- All obstructions occur at the same real Taylor center and the same
height. Covers include the ordinary one-sheeted punctured disk. -/
def CurvatureBoundaryData (k:ℝ→ℝ) (L a b:ℝ) : Prop :=
  ∃(H t:ℝ) (f:ℂ→ℂ),H=sSup (widths k) ∧ 0<H ∧ H<2*L ∧ t∈Icc 0 L ∧
    Represents k H f ∧ AnalyticOnNhd ℂ f (strip H) ∧
    (∀z:ℂ,z=⟨t,H⟩ ∨ z=⟨t,-H⟩ →
      (¬∃g:ℂ→ℂ,MeromorphicAt g z ∧ g=ᶠ[𝓝[strip H] z] f) ∧
      ¬CompatiblePowerCover a b (strip H) z f) ∧
    (realTaylorSeries k t).radius=ENNReal.ofReal H ∧
    limsup (fun n:ℕ=>|iteratedDeriv n k t/(n.factorial:ℝ)|^(1/(n:ℝ))) atTop=H⁻¹

theorem LocatedBoundary.physical_data {k:ℝ→ℝ} {L a b:ℝ} (bd:LocatedBoundary k L (2*L))
    (ap:0<a) : CurvatureBoundaryData k L a b := by
  obtain ⟨H,t,f,eq,hp,ub,ht,rf,hol,bad⟩:=bd
  have rad:=taylor_radius_at_obstruction hp rf hol t (bad _ (Or.inl rfl))
  refine ⟨H,t,f,eq,hp,ub,ht,rf,hol,fun z hz=>⟨bad z hz,fun cover=>bad z hz
    (cover.meromorphic_germ ap ?_)⟩,rad,real_taylor_growth hp rad⟩
  rcases hz with rfl|rfl <;> simp [strip,abs_of_pos hp]

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

/-- Geometric alternatives and the complementary analytic obstruction for
every closed physical similarity immersion, with no extension hypothesis. -/
theorem geometry_or_located_curvature_obstruction (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) ∨ CurvatureBoundaryData c.k c.period a b := by
  by_cases mg:GlobalMeromorphicTrace c.k
  · exact (c.meromorphic_curvature_circle_or_bernoulli a b vx vy law mg).imp_right Or.inl
  · obtain ⟨p,_⟩:=c.exists_centered_profile_with_curvature a b vx vy law
    exact Or.inr (Or.inr ((c.located_boundary_two_periods a b vx vy law mg).physical_data (p.dilation_pos c.period_pos)))

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip

theorem exists_two_crossing_curvature_boundary_data :
    ∃P:Seed,DoublePointEvolution P ∧ CurvatureBoundaryData P.I.k P.L 1 P.b := by
  obtain ⟨P,ev⟩:=exists_primitive_two_double_point_evolution
  exact ⟨P,ev,(two_crossing_two_period_boundary ev.evolution).physical_data (by norm_num)⟩

end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.nonconstant_real_jet_growth
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.geometry_or_located_curvature_obstruction
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_curvature_boundary_data
