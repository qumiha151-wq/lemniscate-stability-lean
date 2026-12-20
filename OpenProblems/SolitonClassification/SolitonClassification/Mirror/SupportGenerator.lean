import SolitonClassification.Mirror.MarkedPrimitive

/-! # The least support period in physical and normalized arclength -/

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

namespace Wind
variable {σ : ℝ} {N M d : ℕ} {p : Journey} (w : Wind σ N M d p)

def unitLap := p.length/w.actual.A

include w

theorem support : w.actual.SupportLap w.unitLap := p.support_period _ _
theorem arclength : w.actual.A*w.unitLap=p.length := mul_div_cancel₀ _ w.actual.Ap.ne'
theorem rotation : w.actual.totalTurn w.unitLap=p.turn := p.lap_turn _ _
theorem copies_eq : w.actual.c.period=d*(w.actual.A*w.unitLap) := by rw [w.arclength];rfl

theorem periods (h : p.Primitive) {u : ℝ} :
    w.actual.SupportLap u ↔ ∃ m : ℕ, 0<m ∧ u=m*w.unitLap := by
  constructor
  · intro v
    obtain ⟨m,b,e⟩ := h _ (mul_pos w.actual.Ap v.positive) v.k
    refine ⟨m,b,mul_left_cancel₀ w.actual.Ap.ne' ?_⟩
    rw [e,mul_left_comm,w.arclength]
  rintro ⟨m,b,rfl⟩
  constructor
  · exact mul_pos (by exact_mod_cast b) w.support.positive
  all_goals rw [mul_left_comm]
  · exact w.support.k.nat_mul m
  · exact w.support.v.nat_mul m
  · exact w.support.normal.nat_mul m
  exact w.support.tangent.nat_mul m

theorem least (h : p.Primitive) (u : ℝ) (v : w.actual.SupportLap u) : w.unitLap≤u := by
  obtain ⟨m,b,e⟩ := (w.periods h).mp v
  rw [e];exact le_mul_of_one_le_left w.support.positive.le (by exact_mod_cast b)

theorem changes :
    (w.actual.zerosOn 0 w.unitLap (crossings w.actual.c.k)).ncard=2*p.j := by
  rw [Profile.zerosOn,Profile.arcAt,Profile.arcAt,mul_zero,add_zero,w.arclength]
  simpa only [Nat.cast_one,one_mul,mul_one] using! p.regular_crossings 1 w.actual.o

theorem nonshort (h : p.Primitive) (b : 1<p.j) : ¬w.actual.TwoRoots := by
  rintro ⟨u,k,e⟩
  have v : w.actual.zerosOn 0 w.unitLap (crossings w.actual.c.k) ⊆
      w.actual.zerosOn 0 u (crossings w.actual.c.k) :=
    inter_subset_inter_left _ (Ico_subset_Ico_right
      (w.actual.arcAt_strict.monotone (w.least h u k)))
  have s := Set.ncard_le_ncard v (Set.finite_of_ncard_ne_zero (by omega))
  rw [w.changes] at s
  omega

end Wind

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.periods
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.nonshort
