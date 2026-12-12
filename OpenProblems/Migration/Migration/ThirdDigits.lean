import Migration.FirstDigits

/-! Integer evaluations for the fourth derivative, clock derivative
basis, primitive and residual in the third comparison. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open Lean Elab Term
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 25000
set_option Elab.async false

def fourthAndClock (l : List Raw) : Sheet × Sheet := Id.run do
  let mut f := empty
  let mut p := empty
  for a in l do
    let t := a.time
    let k := a.space
    let z := (a.re,a.im)
    f := f.modify t fun row => row.set! k (QuadraticWords.mul
      ((if t==0 then 2 else 1)*(k:Int)^4) z)
    p := p.modify t fun row => row.set! k
      (if k==0 then (2*a.re,0) else (2*a.re,2*a.im))
  return (f,p)

elab "thirdCodes%" : term => do
  let (f,p) := fourthAndClock angle
  let (_,q,_,r) := propose angle
  let ty := Lean.mkConst ``Code
  let l := Lean.mkApp (Lean.mkConst ``List [.zero]) ty
  let z := mkApp (Lean.mkConst ``List.nil [.zero]) l
  let cons (a b : Expr) := mkApp3 (Lean.mkConst ``List.cons [.zero]) l a b
  return cons (sheetTerm f) (cons (sheetTerm p) (cons (sheetTerm q) (cons (sheetTerm r) z)))

noncomputable def thirdCodes : List (List Code) := thirdCodes%
noncomputable def fCodes := thirdCodes.getD 0 []
noncomputable def aCodes := thirdCodes.getD 1 []
noncomputable def qCodes := thirdCodes.getD 2 []
noncomputable def rCodes := thirdCodes.getD 3 []

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.thirdCodes
