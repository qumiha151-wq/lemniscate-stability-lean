import SolitonClassification.Reflection.SameCounts
import SolitonClassification.ArcSimilarArcs

/-! # From equality of unparametrized images up to similarity to related signed curvatures -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Images
open ShapeMoments.Shooting

def marked (p : Profile) : ShapeMoments.Marked :=
  ⟨p.c,p.a,p.b,0,0,p.law'⟩

theorem periodic (p : Profile) : Function.Periodic p.X p.c.period := by
  intro s
  change (p.c.x (s+p.c.period):ℂ)+(p.c.y (s+p.c.period):ℂ)*Complex.I=
    (p.c.x s:ℂ)+(p.c.y s:ℂ)*Complex.I
  rw [p.c.periodic_x s,p.c.periodic_y s]

theorem rates (p q : Profile) :
    Related (range p.X) (range q.X) ↔ RelatedRates p.c.k q.c.k := by
  have u : Regular p.X 1 := regular (marked p)
  have v : Regular q.X 1 := regular (marked q)
  exact related_rates u v (pos_turns p.c) (pos_turns q.c)
    (periodic p) (periodic q) p.c.period_pos q.c.period_pos

end Images

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.rates
