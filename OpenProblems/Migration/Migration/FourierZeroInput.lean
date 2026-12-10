import Migration.FourierRawData

namespace MigrationGeometry.NormalJacobi.Rounding.Input

def zeroInput (l : List Raw) : Bool := l.all fun a=>decide (a.space≠0 ∨ a.im=0)

def fourZeroInputs (angle c b a : List Raw) : Bool :=
  zeroInput angle && (zeroInput c && (zeroInput b && zeroInput a))

theorem zeroInput_iff (l : List Raw) : zeroInput l=true ↔ ∀a∈l, a.space=0 → a.im=0 := by
  constructor
  · intro h a ha hk
    have q : a.space≠0 ∨ a.im=0 := of_decide_eq_true (List.all_eq_true.mp h a ha)
    exact q.resolve_left fun hn=>hn hk
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    apply decide_eq_true
    by_cases hk:a.space=0
    · exact Or.inr (h a ha hk)
    · exact Or.inl hk

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.zeroInput_iff
