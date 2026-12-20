import SolitonClassification.Mirror.LabelExhaustion

/-! # Exhaustion by the two constructed nonshort images -/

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

theorem other_sign (M : ℕ) : Sign (otherSign M) := by
  rw [otherSign];split
  · exact .inr rfl
  exact .inl rfl

theorem exhaust_long {B δ ε : ℝ} {N M : ℕ} {p q : Journey}
    (v : Packet 1 target B δ ε N M p)
    (u : Packet (otherSign M) (otherAxis M) B δ ε N M q)
    (t : Resolves B δ N) (d : 0<δ) (e : ε≤margin)
    {r : Profile} (z : LongForm B δ N M r) (b : HasMirror r) :
    Equivalent v.wind.actual r ∨ Equivalent u.wind.actual r := by
  have i := v.wind.winding
  obtain ⟨σ,a,h,j,l⟩ := t.covers d i z b
  obtain ⟨x,y⟩ := v.both t e high
  obtain ⟨w,k⟩ := u.both t e (other_axis M)
  rcases all_labels v.wind.prime h j with f|f|f|f
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact .inl (x.same l h j i)
  · rw [←f] at y
    exact .inl (y.same l h j i)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact .inr (w.same l h j i)
  rw [←f] at k
  exact .inr (k.same l h j i)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.exhaust_long
