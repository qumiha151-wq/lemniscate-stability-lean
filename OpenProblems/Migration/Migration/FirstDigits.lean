import Migration.FirstShape
import Migration.EnergyColumns

/-! Candidate evaluations at the energy radix. The kernel verifies their
values from the two original lists in separate per-row reductions. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open Lean Elab Term
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

partial def tree (p : QuadraticWords.Row) (k n : Nat) : Code :=
  if n≤1 then allModes p k
  else
    let half := n/2
    EnergyInput.plus (tree p k half) (move half (tree p (k+half) (n-half)))

def intTerm (z : Int) : Expr :=
  match z with
  | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

def pairTerm (c : Code) : Expr := mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero])
  (Lean.mkConst ``Int) (Lean.mkConst ``Int) (intTerm c.1) (intTerm c.2)

def sheetTerm (p : Sheet) : Expr := Id.run do
  let ty := Lean.mkConst ``Code
  let mut acc := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for a in p.reverse do
    acc := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty (pairTerm (tree a 0 (2*N+1))) acc
  return acc

elab "firstSlopeCodes%" : term => do
  return sheetTerm (derivatives angle).1

elab "firstSquareCodes%" : term => do
  let raw := QuadraticWords.pack (derivatives angle).1
  let mut u : Sheet := #[]
  for t in [0:11] do
    let vals := middle (QuadraticWords.mul 2 (productAt raw raw t true))
    u := u.push (vals.map fun z => rounded 52 z)
  return sheetTerm u

noncomputable def slopeCodes : List Code := firstSlopeCodes%
noncomputable def squareCodes : List Code := firstSquareCodes%
noncomputable def codeAt (p : List Code) (i : ℕ) := p.getD i (0,0)

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.squareCodes
