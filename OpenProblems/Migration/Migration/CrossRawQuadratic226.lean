import Migration.CrossRaw226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

abbrev gaussianScale (c : ℤ) (z : ℤ×ℤ) := (c*z.1,c*z.2)
abbrev gaussianProduct (z w : ℤ×ℤ) := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

/-- Forty times the square of the Fourier grid times the second residual,
in integer coefficient units. The shift aligns every term with a product
of two fields. -/
def lowValue (f h : ℤ) (v da b a : ℤ×ℤ) : ℤ×ℤ :=
  add (-f^2*h^2,0) (add (gaussianScale (-100) (gaussianProduct v v))
    (add (gaussianScale (40*f*h) da) (add (gaussianScale (80*f*h) b)
      (gaussianScale (-40) (gaussianProduct a a)))))

open Source226 in
def lowConcrete : ℤ×ℤ :=
  let p:=fieldPack 128 433 10 108
  lowValue F (place 128 4438) (p vSpec angle) (p daSpec witnessA)
    (p bSpec witnessB) (p aSpec witnessA)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
