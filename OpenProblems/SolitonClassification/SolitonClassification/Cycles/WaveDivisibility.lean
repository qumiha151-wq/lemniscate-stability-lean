import SolitonClassification.Cycles.RepeatedAmounts

/-! # A common divisor of both counts must divide the support multiplicity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem least_waves {g : p.slow.Chart} {m n : ℕ} {u : ℝ}
    (r : p.Runs g (L/p.A) m) (s : p.Runs g u n) :
    m ∣ n := by
  obtain ⟨k,_,w⟩ := multiples_of_least h.least
    (show p.A*u∈Times p from ⟨mul_pos p.Ap s.lap.positive,s.lap.k⟩)
  have y : u=k*(L/p.A) := by
    rw [←mul_div_assoc,eq_div_iff p.Ap.ne',mul_comm]
    exact w
  exact ⟨k,by rw [waves_scale r s y,Nat.mul_comm]⟩

theorem divisor_of_count {N M : ℕ} (c : Mirror.Counted N M p) (g : p.slow.Chart) :
    d ∣ M := by
  obtain ⟨m,r⟩ := p.runs h.physical.1 g
  exact ⟨m,base_count h c r⟩

theorem divisor_of_index {N M k n : ℕ} {g : p.slow.Chart} {u : ℝ}
    (c : Mirror.Counted N M p) (t : M=k*n) (s : p.Runs g u n) :
    k ∣ d := by
  obtain ⟨m,r⟩ := p.runs h.physical.1 g
  obtain ⟨j,y⟩ := least_waves h r s
  refine ⟨j,mul_right_cancel₀ (show m≠0 by have := r.positive;omega) ?_⟩
  rw [←base_count h c r,t,y,mul_assoc,mul_comm m]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.least_waves
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.divisor_of_count
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.divisor_of_index
