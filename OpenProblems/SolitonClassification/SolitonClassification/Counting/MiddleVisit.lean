import SolitonClassification.Counting.SmallAngles

/-! # Identify the small-angle visits in the original physical period. -/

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

variable {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d K s t : ℝ}
    (w : BandGrid g d N M K)
include w

theorem BandGrid.identified {i : Address N M} (b : Nat.Coprime N M)
    (c : 0<K) (z : K^2<twoThirds p.H) (e : Encodes g d i s t) :
    (sineAt p s t<K⁻¹ ↔ i∈middle N M) ∧
      (sineAt p s t<K⁻¹ → band K (twoThirds p.H*sineAt p s t)) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := e
  obtain ⟨u,v⟩ := turn_index i
  have l := w i.1 i.1.isLt (turn i) v u x y h
  unfold firstParam otherParam parameter sineAt
  rw [rep_T,rep_T]
  unfold multiplier at l
  split at l
  next f =>
    have a := scaled_small c z l
    have q : i∈middle N M := (half_residue u v b).mp f
    exact ⟨iff_of_true a q,fun _ => l⟩
  next f =>
    rw [one_mul] at l
    have q : i∉middle N M := (half_residue u v b).not.mp f
    exact ⟨iff_of_false (not_lt.mpr l.1) q,fun j => (l.1.not_gt j).elim⟩

theorem BandGrid.bounds (h : Grid g d N M) (j : 0<N) (v : p.Runs g p.length M)
    (b : Nat.Coprime N M) (c : 0<K) (z : K^2<twoThirds p.H)
    (a : Collision p s t) (u : sineAt p s t<K⁻¹) : band K (twoThirds p.H*sineAt p s t) := by
  obtain ⟨_,e⟩ := h.cover j v a
  exact (w.identified b c z e).2 u

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.BandGrid.identified
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.BandGrid.bounds
