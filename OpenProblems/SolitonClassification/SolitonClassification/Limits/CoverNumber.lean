import SolitonClassification.Limits.ReducedAngle

/-! # The least positive period divides every other traversal length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem periodic_number {f : ℝ → ℂ} {u v : ℝ} (i : 0<u) (j : 0<v)
    (m : Function.Periodic f u) (n : Function.Periodic f v)
    (b : ∀ x, 0<x → Function.Periodic f x → v≤x) :
    ∃ d : ℕ, 0<d ∧ u=d*v := by
  let d := ⌊u/v⌋₊
  have z : d*v≤u := (le_div_iff₀ j).mp (Nat.floor_le (div_pos i j).le)
  have l : u<(d+1:ℝ)*v := (div_lt_iff₀ j).mp (Nat.lt_floor_add_one _)
  have e : u=d*v := by
    by_contra a
    have k := b _ (sub_pos.mpr (lt_of_le_of_ne z (Ne.symm a))) (m.sub_period (n.nat_mul d))
    linarith
  exact ⟨d,by by_contra! c;rw [show d=0 by omega,Nat.cast_zero,zero_mul] at e;linarith,e⟩

theorem SameCurve.period {p q : Profile} (h : SameCurve q p) :
    Function.Periodic q.X p.c.period := by
  obtain ⟨ρ,_,b,w⟩ := h
  intro t
  have k : p.X (t-b+p.c.period)=p.X (t-b) := p.c.lowBendingCurve.curve_periodic _
  have d := (w (t-b+p.c.period)).1
  rw [add_right_comm,sub_add_cancel,k,←(w (t-b)).1,sub_add_cancel] at d
  exact d

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.periodic_number
#print axioms ClosedSimilarity.Limits.Branch.SameCurve.period
