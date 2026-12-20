import SolitonClassification.Counting.MiddleVisit

/-! # The number of distinct small-angle points on the curve is M or zero by parity. -/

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

theorem BandGrid.narrow_count (h : Grid g d N M) (j : 0<N) (v : p.Runs g p.length M)
    (b : Nat.Coprime N M) (c : 0<K) (z : K^2<twoThirds p.H) :
    (narrow p K).ncard=if Even N then M else 0 := by
  choose u y a using h.realized
  have D := h.double_only j v b
  have l (i : Address N M) : p.X (u i)∈narrow p K ↔ i∈middle N M :=
    (D.small (h.collision (a i)).1).trans (w.identified b c z (a i)).1
  have p₁ : BijOn u (middle N M) (visits p ∩ p.X ⁻¹' narrow p K) := by
    refine ⟨fun i m => ⟨⟨_,(h.collision (a i)).1⟩,(l i).mpr m⟩,?_,?_⟩
    · intro i _ k _ e
      exact h.address v b (a i) (e.symm ▸ a k : Encodes g d k (u i) (y k))
    · rintro x ⟨⟨t,m⟩,n⟩
      obtain ⟨i,o⟩ := h.cover j v m
      have r := (h.unique (a i) o).1
      exact ⟨i,(l i).mp (by rw [r];exact n),r⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
  rw [←D.subtwice (h.visit_count j v b).1 (narrow_sub _ _),←p₁.ncard_eq,middle_size j]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.BandGrid.narrow_count
