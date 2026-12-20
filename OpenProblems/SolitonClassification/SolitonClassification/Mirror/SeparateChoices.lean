import SolitonClassification.Mirror.LabelPairs

/-! # Two inequivalent representatives, chosen according to the parity of the inflection count -/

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

open ShapeMoments.Shooting

def otherSign (M : ℕ) : ℝ := if Even M then -1 else 1
def otherAxis (M : ℕ) : ℝ := if Even M then target else target⁻¹

theorem other_label {N M : ℕ} (c : Nat.Coprime N M) :
    (otherSign M,otherAxis M)≠((1:ℝ),target) ∧
    (otherSign M,otherAxis M)≠partner N M 1 target := by
  have d := high.distinct
  have k := (parity c).2.2.2.1
  by_cases t : Even M
  · have e := Nat.odd_iff.mp (k.mpr t)
    simp [otherSign,otherAxis,t,partner,axisValue,e,one_div,Ne.symm d]
    norm_num
  have e := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt k.mp t))
  simp [otherSign,otherAxis,t,partner,axisValue,e,d]

theorem other_axis (M : ℕ) : Axis (otherAxis M) := by
  rw [otherAxis];split
  · exact high
  exact low

theorem separate {p q : Journey} {B δ ε : ℝ} {N M : ℕ}
    (v : Packet 1 target B δ ε N M p)
    (u : Packet (otherSign M) (otherAxis M) B δ ε N M q)
    (d : ε≤margin) :
    ¬Related (range v.wind.actual.X) (range u.wind.actual.X) := by
  intro e
  obtain ⟨j,k⟩ := other_label v.wind.prime
  exact (v.labels u high (other_axis M) d e).elim j k

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.other_label
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.separate
