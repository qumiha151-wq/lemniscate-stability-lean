namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- One element of the nonnegative space/time frequency quadrant in the
archived integer arrays. The two integers are Cartesian coordinates. -/
structure Raw where
  time : Nat
  space : Nat
  re : Int
  im : Int
  deriving Repr

structure Spec where
  order : Nat
  rootNum : Nat
  rootDen : Nat
  sourceDen : Nat
  grid : Nat

def Spec.divisor (s : Spec) := 2*s.sourceDen*s.rootNum^s.order

/-- Multiplication by i^order, then (k*q)^order. The zero time
mode compensates for the factor 2 in the common cosine denominator. -/
def Raw.numerator (a : Raw) (s : Spec) : Int × Int :=
  let rotated : Int × Int := match s.order%4 with
    | 0 => (a.re,a.im)
    | 1 => (-a.im,a.re)
    | 2 => (-a.re,-a.im)
    | _ => (a.im,-a.re)
  let scale : Int := ((a.space*s.rootDen)^s.order*(if a.time=0 then 2 else 1)*s.grid : Nat)
  (rotated.1*scale,rotated.2*scale)

def Raw.copies (a : Raw) : Nat := (if a.time=0 then 1 else 2)*(if a.space=0 then 1 else 2)

end MigrationGeometry.NormalJacobi.Rounding.Input
