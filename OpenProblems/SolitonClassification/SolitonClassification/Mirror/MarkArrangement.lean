import SolitonClassification.Mirror.SimilarityCount

/-! # The two mirror points in a least curvature period and their measured levels -/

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

structure EndPair (ε u v : ℝ) (M : ℕ) (p : Profile) : Prop where
  period : ∃ L, IndexOf p L (copies M) ∧
    Ico 0 L ∩ {s | MirrorPoint p.X s}=({0,L/2}:Set ℝ) ∧
    |relativeStress p 0-u|<ε ∧ |relativeStress p (L/2)-v|<ε
  start : 0<p.c.k 0

theorem Packet.end_pair {σ a B δ ε η : ℝ} {N M : ℕ} {p : Journey}
    (f : Packet σ a B δ η N M p) (w : η≤ε) :
    EndPair ε (level a) (level (axisValue (quarters N M) a)) M f.wind.actual :=
  ⟨⟨p.length,f.wind.period_index f.primitive,f.wind.exact_marks f.primitive,
    f.marks.first.trans_le w,f.marks.second.trans_le w⟩,f.marks.start.1⟩

def Arrangement (ε : ℝ) (M : ℕ) (p q : Profile) :=
  (Odd M → EndPair ε 1 1 M p ∧ EndPair ε (target^2) (target^2) M q) ∧
  (Even M → EndPair ε 1 (target^2) M p ∧ EndPair ε 1 (target^2) M q ∧
    0<p.rotation*p.c.k 0 ∧ q.rotation*q.c.k 0<0)

theorem mark_arrangement {B δ ε η : ℝ} {N M : ℕ} {p q : Journey}
    (v : Packet 1 target B δ η N M p)
    (u : Packet (otherSign M) (otherAxis M) B δ η N M q)
    (w : η≤ε) : Arrangement ε M v.wind.actual u.wind.actual := by
  have f := v.end_pair w
  have g := u.end_pair w
  have h := (parity v.wind.prime).2.2.2.1
  constructor
  · intro t
    have i := Nat.not_even_iff_odd.mpr t
    have j := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt h.mp i))
    simp only [axisValue,j,↓reduceIte,otherAxis,i,level_high,level_low] at f g
    exact ⟨f,g⟩
  intro t
  have j := Nat.odd_iff.mp (h.mpr t)
  simp only [axisValue,j,otherAxis,t,↓reduceIte,one_div,level_high,level_low,
    show ¬(1:ℕ)=0 by decide] at f g
  refine ⟨f,g,?_,?_⟩
  · apply mul_pos _ f.start
    have := v.wind.winding
    rw [v.wind.marked.rotation]
    positivity
  apply mul_neg_of_neg_of_pos _ g.start
  have := u.wind.winding
  rw [u.wind.marked.rotation,otherSign,if_pos t,neg_one_mul,neg_mul]
  exact neg_neg_of_pos (by positivity)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.end_pair
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mark_arrangement
