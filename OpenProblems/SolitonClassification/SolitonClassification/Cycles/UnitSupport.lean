import SolitonClassification.Cycles.SimpleCrossings

/-! # The winding and wave count on the least support period -/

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

structure LeastData (p : Profile) (L : ℝ) (N M d : ℕ) : Prop where
  index : IndexOf p L d
  prime : Nat.Coprime N M
  order : (rotations p).ncard=d
  short : p.TwoRoots → d=M ∧ ∀ g : p.slow.Chart, p.Runs g (L/p.A) 1
  long : ¬p.TwoRoots → d=Mirror.copies M ∧ |p.totalTurn (L/p.A)|=quarters N M*π ∧
    (∀ g : p.slow.Chart, p.Runs g (L/p.A) (oscillations M)) ∧
    Nat.Coprime (quarters N M) (oscillations M)

theorem runs_base {N M m : ℕ} (c : Mirror.Counted N M p) (b : M=d*m) (g : p.slow.Chart) :
    p.Runs g (L/p.A) m := by
  obtain ⟨n,u⟩ := p.runs h.physical.1 g
  have t := mul_left_cancel₀ h.pos.ne' (b.symm.trans (base_count h c u))
  exact t.symm ▸ u

theorem least_data {N M : ℕ} (j : 0<N) (f : First p) (c : Mirror.Counted N M p)
    (g : p.slow.Chart) (w : ¬p.TwoRoots → d=(2*N).gcd M) :
    LeastData p L N M d := by
  have v : Nat.Coprime N M := first_coprime h f c (by
    by_cases x : p.TwoRoots
    · exact .inl (short_index h c x g)
    exact .inr (w x))
  refine ⟨h,v,h.order f (c.nonzero j),fun a => ?_,fun a => ?_⟩
  · have b := short_index h c a g
    exact ⟨b,runs_base h c (by rw [b,mul_one])⟩
  have b := (w a).trans (support_parity v)
  obtain ⟨r,s,k,_⟩ := parity v
  refine ⟨b,?_,runs_base h c (by rw [b,mul_comm];exact r),k⟩
  apply mul_left_cancel₀ (show (d:ℝ)≠0 by exact_mod_cast h.pos.ne')
  rw [lap_rotation h c,←mul_assoc (d:ℝ),←Nat.cast_mul,b,s]
  push_cast
  ring

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.least_data
