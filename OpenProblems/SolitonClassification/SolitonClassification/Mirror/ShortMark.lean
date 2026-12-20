import SolitonClassification.Mirror.MarkedSymmetryOrder

/-! # Turning a symmetric crest of a short solution into an actual mirror mark -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem normal_of_crest {p : Profile} (g : p.slow.Chart)
    (b : p.b=0) (k : p.along (g.time 0)=0) :
    NormalMark p (p.arcAt (g.time 0)) := by
  have y := g.velocity 0
  rw [Motion.phaseAt,mul_zero,zero_add,crest_data.2] at y
  have x := p.tangent_load (g.live (g.time 0))
  rw [k,y,zero_mul,mul_zero,sub_zero] at x
  change p.slow.J _/p.slow.w _=0 at y
  have v := (div_eq_zero_iff.mp y).resolve_right (g.live _).ne'
  change p.c.v _/p.A^2=0 at v
  refine ⟨(div_eq_zero_iff.mp v).resolve_right (sq_pos_of_pos p.Ap).ne',?_⟩
  change (p.a*p.c.tangentSupport _-p.b*p.c.normalSupport _)/p.A=0 at x
  rw [b,zero_mul,sub_zero] at x
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp x).resolve_right p.Ap.ne')).resolve_left p.ap.ne'

theorem short_mirror :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → p.rotation≠0 → HasMirror p := by
  obtain ⟨R,h⟩ := short_reversal
  obtain ⟨S,v⟩ := short_is_pure
  refine ⟨max R S,fun p b m e => ?_⟩
  obtain ⟨g⟩ := (h p (le_of_max_le_left b) m).1
  obtain ⟨u,k⟩ := v p (le_of_max_le_right b) m
  exact (has_mirror e).mpr ⟨u,_,normal_of_crest g u (k g)⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.normal_of_crest
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.short_mirror
