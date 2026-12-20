import SolitonClassification.Reflection.StressHomogeneity

/-! # The normalized stress range is an invariant of the plane image -/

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

def spectrum (p : Profile) := range fun t => Radius.stress p.c t/p.H

theorem minimum (p : Profile) : IsLeast (spectrum p) p.minimumStress := by
  obtain ⟨y,_,h,l⟩ := p.least_stress
  constructor
  · refine ⟨p.arcAt y,?_⟩
    rwa [p.slow_size,p.A_sq] at h
  rintro _ ⟨t,rfl⟩
  have b := l ((t-p.o)/p.A)
  rw [p.slow_size,p.A_sq,Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel] at b
  exact b

theorem invariant {p q : Profile} (v : Related (range p.X) (range q.X)) :
    spectrum p=spectrum q := by
  obtain ⟨j,s,r,u,k⟩ := (rates p q).mp v
  have e (t : ℝ) :
      Radius.stress q.c t/q.H=Radius.stress p.c (s+r*t)/p.H := by
    rw [scale k u,stress k,mul_div_mul_left _ _ (pow_ne_zero _ u)]
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    refine ⟨(t-s)/r,?_⟩
    simp only [e,mul_div_cancel₀ _ u,add_sub_cancel]
  rintro _ ⟨t,rfl⟩
  exact ⟨_,(e t).symm⟩

theorem distinct {p q : Profile} (h : p.minimumStress≠q.minimumStress) :
    ¬Related (range p.X) (range q.X) := by
  intro v
  have k := minimum p
  rw [invariant v] at k
  exact h (k.unique (minimum q))

end Images

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.invariant
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.distinct
