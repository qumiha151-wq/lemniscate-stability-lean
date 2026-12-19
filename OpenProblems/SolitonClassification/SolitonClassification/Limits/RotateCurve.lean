import SolitonClassification.Limits.RotatePositions

/-! # One rotation and one shift of physical arclength match the entire curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Agreement
variable {p q : Profile} {g : p.slow.Chart} {k : q.slow.Chart} (a : Agreement g k)
include a

theorem congruent :
    ∃ ρ : ℂ, ‖ρ‖=1 ∧ ∃ s : ℝ, ∀ u : ℝ,
      p.X (u+s)=ρ*q.X u ∧ p.T (u+s)=ρ*q.T u ∧ p.c.k (u+s)=q.c.k u := by
  obtain ⟨ρ,n,j⟩ := a.tangent
  refine ⟨ρ,n,p.arcAt (g.time 0)-q.arcAt (k.time 0),fun u => ?_⟩
  obtain ⟨t,r⟩ := k.time.surjective ((u-q.o)/q.A)
  have b : q.arcAt (k.time t)=u := by
    rw [Profile.arcAt,r,mul_div_cancel₀ _ q.Ap.ne'];ring
  have d : u+(p.arcAt (g.time 0)-q.arcAt (k.time 0))=p.arcAt (g.time t) := by
    rw [←a.translated t,b];ring
  rw [d,←b]
  refine ⟨?_,j t,?_⟩
  · have y : p.X (p.arcAt (g.time t))/p.A=ρ*(q.X (q.arcAt (k.time t))/q.A) :=
      a.position (j t)
    rw [a.scale,←mul_div_assoc] at y
    exact (div_left_inj' (Complex.ofReal_ne_zero.mpr q.Ap.ne')).mp y
  have e : p.c.k (p.arcAt (g.time t))/p.A=q.c.k (q.arcAt (k.time t))/q.A := a.curvature t
  rw [a.scale] at e
  exact (div_left_inj' q.Ap.ne').mp e

end Agreement

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Agreement.congruent
