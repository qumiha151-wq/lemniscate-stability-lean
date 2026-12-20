import SolitonClassification.Reflection.FirstReturns

/-! # Relating the minimum of physical stress to the shooting normalization -/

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

namespace Journey
variable (p : Journey)

variable {m n : ℕ} (h : RationalTurn p.turn m n)

theorem at_stress (x : ℝ) : Radius.stress (p.realize h).c x=p.R^2*p.arc.w (p.parameter x) :=
  p.stress_eq h.2.1 h.closes x

theorem peak_value :
    (p.realize h).H=p.R^2*p.arc.w (p.parameter (p.realize h).o) := p.at_stress h _

theorem at_minimum (x : ℝ) :
    (p.realize h).minimumStress*(p.realize h).H≤p.R^2*p.arc.w x := by
  let q := p.realize h
  obtain ⟨_,_,_,l⟩ := q.least_stress
  have v := l ((p.clock x-q.o)/q.A)
  rw [q.slow_size,q.A_sq,Profile.arcAt,mul_div_cancel₀ _ q.Ap.ne',add_sub_cancel] at v
  have r := (le_div_iff₀ q.Hp).mp v
  rw [←p.clock.symm_apply_apply x,←parameter,←p.at_stress h]
  exact r

theorem min_occurs :
    ∃ x : ℝ, (p.realize h).minimumStress*(p.realize h).H=p.R^2*p.arc.w x := by
  let q := p.realize h
  obtain ⟨y,_,e,_⟩ := q.least_stress
  rw [q.slow_size,q.A_sq] at e
  refine ⟨p.parameter (q.arcAt y),?_⟩
  rw [←p.at_stress h]
  exact (eq_div_iff q.Hp.ne').mp e.symm

theorem min_nonneg : 0≤(p.realize h).minimumStress := by
  obtain ⟨x,k⟩ := p.min_occurs h
  exact nonneg_of_mul_nonneg_left (k.symm ▸
    (mul_pos (sq_pos_of_pos p.Rp) (p.wp x)).le) (p.realize h).Hp

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.at_minimum
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.min_occurs
