import SolitonClassification.Cycles.TurnDivisibility

/-! # The support multiplicity is gcd of the wave count and twice the winding -/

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

theorem index_formula {δ : ℝ} {N M : ℕ}
    (c : Mirror.Counted N M p) (v : δ≤p.minimumStress) (w : ¬p.TwoRoots)
    (g : p.slow.Chart) (t : ∀ k, k ∣ 2*N → Splits δ N k p)
    (e : Estimate p (L/p.A) (π/(4*N+1))) :
    d=(2*N).gcd M := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ⟨_,angle_count h c e⟩ (divisor_of_count h c g)
  let k := (2*N).gcd M
  have b : k ∣ M := Nat.gcd_dvd_right _ _
  have y := (Nat.mul_div_cancel' b).symm
  have r : Mirror.Counted N (k*(M/k)) p := by rw [←y];exact c
  obtain ⟨u,a⟩ := t k (Nat.gcd_dvd_left _ _) v w _ r g
  exact divisor_of_index h c y a

omit h in
theorem exact_index {δ : ℝ} (i : 0<δ) {N : ℕ} (j : 0<N) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → ¬p.TwoRoots →
      ∀ M, Mirror.Counted N M p → ∀ L d, IndexOf p L d → d=(2*N).gcd M := by
  obtain ⟨S,s⟩ := high_chart i
  obtain ⟨T,t⟩ := all_divisors i j
  obtain ⟨U,u⟩ := bounded_rotation i (by positivity : 0<π/(4*N+1)) (N*(2*π))
  refine ⟨max S (max T U),fun p b v k M c L d e => ?_⟩
  simp only [max_le_iff] at b
  obtain ⟨g⟩ := s _ b.1 v
  exact index_formula e c v k g (t _ b.2.1)
    (u _ b.2.2 k _ ⟨v,e.physical.1,.inr (lap_bounded e c)⟩)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.index_formula
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.exact_index
