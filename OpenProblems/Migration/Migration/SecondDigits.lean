import Migration.FirstDigits

/-! The integer evaluations for the two derivatives and the mean
entering the second comparison. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open Lean Elab Term
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 25000
set_option Elab.async false

def derivativeRow (p : QuadraticWords.Row) : QuadraticWords.Row := Id.run do
  let mut q : QuadraticWords.Row := #[]
  for i in [0:p.size] do
    let n : Int := i
    let z := p[i]!
    q := q.push (-n*z.2,n*z.1)
  return q

def middleTerm (u : Sheet) : Expr := Id.run do
  let ty := Lean.mkConst ``Code
  let mut acc := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for a in u.reverse do
    acc := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty (pairTerm (move 5400 a[0]!)) acc
  return acc

elab "secondCodes%" : term => do
  let raw := (derivatives angle).2.1
  let (_,q,m,_) := propose angle
  let ty := Lean.mkConst ``Code
  let l := Lean.mkApp (Lean.mkConst ``List [.zero]) ty
  let z := mkApp (Lean.mkConst ``List.nil [.zero]) l
  let cons (a b : Expr) := mkApp3 (Lean.mkConst ``List.cons [.zero]) l a b
  return cons (sheetTerm raw) (cons (sheetTerm (q.map derivativeRow)) (cons (middleTerm m) z))

noncomputable def secondCodes : List (List Code) := secondCodes%
noncomputable def wCodes := secondCodes.getD 0 []
noncomputable def dCodes := secondCodes.getD 1 []
noncomputable def mCodes := secondCodes.getD 2 []

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.secondCodes
