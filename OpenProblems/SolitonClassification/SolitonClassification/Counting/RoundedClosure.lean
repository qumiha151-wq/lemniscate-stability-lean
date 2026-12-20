import SolitonClassification.Counting.TurnRotation

/-! # Supply both the general and the exceptional closure laws by coprimality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {s : Series} {σ t : ℝ} {N k r : ℕ} {M : ℕ → ℕ}

theorem Turns.half_closes (c : Turns s σ t N M) (u : k<N)
    (h : ∀ n, residue N (M n) k=r) (y : (r:ℝ)/N=1/2) :
    s.Closes (jump N M k) (fun _ => turnAngle σ k) 2 1 := by
  have p : 0<(N:ℝ) := by exact_mod_cast c.positive
  have w : (2:ℝ)*r=N := by linarith [(div_eq_iff p.ne').mp y]
  have g : 2*r=N := by exact_mod_cast w
  filter_upwards [c.winding] with n b
  obtain ⟨v,m⟩ := half_identified (c.prime n) u (by rw [h,g])
  refine ⟨M n,1,c.runs n,by rw [jump,one_mul,m],?_⟩
  rw [b,turnAngle,←v]
  push_cast
  ring

theorem Turns.round_return (c : Turns s σ t N M) (u : k<N) (v : 0<k)
    (h : ∀ n, residue N (M n) k=r) :
    s.Return σ t (jump N M k) (fun _ => turnAngle σ k) N r (2*k) := by
  refine ⟨c.round_many u v,?_,Eventually.of_forall fun _ => spin_turn c.sign k,
    c.positive,c.closes k h,c.half_closes u h⟩
  have q : σ*((↑(2*k:ℕ):ℝ)*π)=turnAngle σ k := by unfold turnAngle;push_cast;ring
  rw [q]
  exact tendsto_const_nhds

theorem Turns.interior (c : Turns s σ t N M) (u : k<N) (v : 0<k)
    (h : ∀ n, residue N (M n) k=r) : (r:ℝ)/N∈Ioo (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := residue_bounds v u (c.prime 0)
  rw [h] at a b
  have p : 0<(N:ℝ) := by exact_mod_cast c.positive
  exact ⟨div_pos (by exact_mod_cast a) p,(div_lt_one p).mpr (by exact_mod_cast b)⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.half_closes
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.round_return
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.interior
