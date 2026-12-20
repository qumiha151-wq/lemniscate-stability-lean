import SolitonClassification.Reflection.AnnularDistance

/-! # The rescaled traces over any one closed period are nonempty compact sets -/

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

namespace Rings
open Axes Oval

def picture (q : Profile) := range (drawing q)

theorem one_period (q : Profile) (a : ℝ) :
    drawing q '' Icc a (a+q.c.period)=picture q :=
  ((Images.periodic q).comp (fun z => z/(q.A:ℂ))).image_Icc q.c.period_pos a

theorem drawing_c (q : Profile) : Continuous (drawing q) := by
  have x : Continuous q.c.x := continuous_iff_continuousAt.mpr fun t => (q.c.dx t).continuousAt
  have y : Continuous q.c.y := continuous_iff_continuousAt.mpr fun t => (q.c.dy t).continuousAt
  change Continuous fun t => ((q.c.x t:ℂ)+(q.c.y t:ℂ)*Complex.I)/(q.A:ℂ)
  exact ((Complex.continuous_ofReal.comp x).add
    ((Complex.continuous_ofReal.comp y).mul continuous_const)).div_const _

theorem compact_picture (q : Profile) : IsCompact (picture q) ∧ (picture q).Nonempty := by
  refine ⟨?_,Set.range_nonempty _⟩
  rw [←one_period q 0]
  exact isCompact_Icc.image (drawing_c q)

theorem compact_annulus {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    IsCompact (annulus a) ∧ (annulus a).Nonempty := by
  refine ⟨(isCompact_closedBall (0:ℂ) D).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_,⟨_,radial i 0⟩⟩
  intro z b
  rw [Metric.mem_closedBall,dist_zero_right]
  exact b.2

theorem trace_image {a : ℝ} (b : 0<a) : range (Oval.trace a)=range (Oval.ellipse a) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩;exact ⟨_,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨elapsed a x/quarterMass a,by rw [Oval.trace,mul_div_cancel₀ _ (quarterMass_pos a).ne',
    at_mass b]⟩

theorem compact_ellipse (a : ℝ) :
    IsCompact (range (Oval.ellipse a)) ∧ (range (Oval.ellipse a)).Nonempty := by
  have w : Function.Periodic (Oval.ellipse a) (2*π) := by
    intro t
    rw [Oval.ellipse,Oval.ellipse,sin_add_two_pi,cos_add_two_pi]
  refine ⟨?_,Set.range_nonempty _⟩
  rw [←w.image_Icc (by positivity) 0]
  exact isCompact_Icc.image (ellipse_c a)

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.one_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.compact_picture
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.compact_annulus
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.compact_ellipse
