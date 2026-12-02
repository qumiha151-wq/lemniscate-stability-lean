import SolitonClassification.FiniteStripClassification
import SolitonClassification.EllipticRotatingObstruction

noncomputable section
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip

/-- The physical rotating seed cannot carry a single-valued meromorphic
curvature on this explicit finite strip, even allowing poles. -/
theorem rotating_no_finite_strip {P:Seed} (ev:PrimitiveEvolution P) :
    ¬StripTrace P.I.k (68*P.L) := by
  intro extn
  obtain ⟨c,_,_,ck,per,law⟩:=P.exists_frenet_data
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature 1 P.b 0 0 law
  have extp:StripTrace p.k (68*c.period) := by rwa [hk,ck,per]
  have globalCurvature:=(finite_strip_iff_global c p hk).mp extp
  rw [hk,ck] at globalCurvature
  exact genuinely_rotating_curvature_not_meromorphic ev globalCurvature

theorem exists_two_crossing_no_finite_strip :
    ∃P:Seed,DoublePointEvolution P ∧ ¬StripTrace P.I.k (68*P.L) := by
  obtain ⟨P,hP⟩:=exists_primitive_two_double_point_evolution
  exact ⟨P,hP,rotating_no_finite_strip hP.evolution⟩

end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_no_finite_strip
