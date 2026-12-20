import SolitonClassification.Mirror.PacketLabels

/-! # Parity pairs the four oriented labels into two classes -/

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

theorem all_labels {N M : ℕ} (c : Nat.Coprime N M) {σ a : ℝ} (s : Sign σ) (v : Axis a) :
    (σ,a)=(1,target) ∨ (σ,a)=partner N M 1 target ∨
    (σ,a)=(otherSign M,otherAxis M) ∨
    (σ,a)=partner N M (otherSign M) (otherAxis M) := by
  obtain ⟨r,w⟩ := (parity c).2.2.2
  by_cases h : Even M
  · have l := Nat.odd_iff.mp (r.mpr h)
    rcases power_sign (oscillations M) with y|y <;> rcases s with rfl|rfl <;>
      rcases axes.mp v with rfl|rfl <;>
        simp [partner,otherSign,otherAxis,h,axisValue,l,y,one_div]
  have l := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt r.mp h))
  have y := (w.resolve_left (mt r.mp h)).neg_one_pow (α:=ℝ)
  rcases s with rfl|rfl <;> rcases axes.mp v with rfl|rfl <;>
    simp [partner,otherSign,otherAxis,h,axisValue,l,y]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.all_labels
