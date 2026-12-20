import SolitonClassification.Mirror.CoveredMarks

/-! # Both marks of a primitive support cycle realize labels of the same image -/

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

theorem Packet.both {B δ ε σ a : ℝ} {N M : ℕ} {p : Journey} (u : Packet σ a B δ ε N M p)
    (t : Resolves B δ N) (d : ε≤margin) (i : Axis a) :
    Label σ a N M u.wind.actual ∧
    Label (partner N M σ a).1 (partner N M σ a).2 N M u.wind.actual := by
  have v : LongForm B δ N M u.wind.actual :=
    ⟨u.high.le,u.lower.le,u.wind.marked.counted,u.support.2.1⟩
  have r : MirrorPoint u.wind.actual.X 0 := by
    have m : 0∈Ico 0 p.length ∩ {s | MirrorPoint u.wind.actual.X s} := by
      rw [u.wind.exact_marks u.primitive];simp
    exact m.2
  have s : MirrorPoint u.wind.actual.X (p.length/2) := by
    have m : p.length/2∈Ico 0 p.length ∩ {s | MirrorPoint u.wind.actual.X s} := by
      rw [u.wind.exact_marks u.primitive];simp
    exact m.2
  have b := t.label v r (show Sign 1 from .inl rfl) (by rw [one_mul];exact u.marks.start.1)
    u.wind.sign u.wind.marked.rotation i (u.marks.first.trans_le d)
  rw [one_mul] at b
  exact ⟨b,t.label v s (power_sign _) u.marks.opposite.1 u.wind.sign u.wind.marked.rotation
    (i.next _) (u.marks.second.trans_le d)⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.both
