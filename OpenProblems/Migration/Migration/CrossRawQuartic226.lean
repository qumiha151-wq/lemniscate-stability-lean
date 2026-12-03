import Migration.CrossRawQuadratic226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

/-- The first centered residual after clearing its common denominator
40 F^4 and aligning degrees at the four-field shift. -/
def topValue (f h : ℤ) (v w j dc b : ℤ×ℤ) : ℤ×ℤ :=
  let vv:=gaussianProduct v v
  add (39*f^4*h^4,0) (add (gaussianScale (120*f^2*h^2) (gaussianProduct w w))
    (add (gaussianScale (140*f^2*h^2) (gaussianProduct v j))
    (add (gaussianScale 50 (gaussianProduct vv vv))
    (add (gaussianScale (40*f^3*h^3) dc)
         (gaussianScale (-40*f^2*h^2) (gaussianProduct b b))))))

open Source226 in
def topConcrete : ℤ×ℤ :=
  let p:=fieldPack 192 777 10 108
  topValue F (place 192 7878) (p vSpec angle) (p wSpec angle) (p jSpec angle)
    (p dcSpec witnessC) (p bSpec witnessB)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
