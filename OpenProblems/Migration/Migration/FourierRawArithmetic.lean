import Migration.FourierRawData

namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- Integer-only version for replaying the input sums without loading any
real-analysis imports into the arithmetic checker. -/
def Raw.countPair (a : Raw) (s : Spec) : Nat × Nat :=
  let d : Int := s.divisor
  let z:=a.numerator s
  let r:=(2*z.1+d)/(2*d)
  let i:=(2*z.2+d)/(2*d)
  (a.copies*(r.natAbs+i.natAbs),a.copies*((z.1-r*d).natAbs+(z.2-i*d).natAbs))

def pureCounts (s : Spec) (l : List Raw) : Nat × Nat :=
  l.foldr (fun a rest=>
    let w:=a.countPair s
    (w.1+rest.1,w.2+rest.2)) (0,0)

def pureFits (s : Spec) (l : List Raw) (L center error : Nat) : Bool :=
  let w:=pureCounts s l
  decide (0<s.divisor ∧ 0<s.grid ∧ 0<L ∧ w.1*L=center*s.grid ∧ w.2*L=error*(s.divisor*s.grid))

end MigrationGeometry.NormalJacobi.Rounding.Input
