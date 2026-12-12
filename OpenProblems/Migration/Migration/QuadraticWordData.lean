import Migration.QuadraticWordEngine

/-! Generate the witness table from the existing archive during
elaboration. Its entries are closed lists of ordinary numeral terms. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open Lean Elab Term
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private def listTerm (ty : Expr) (xs : Array Expr) : Expr := Id.run do
  let mut acc := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for x in xs.reverse do
    acc := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty x acc
  return acc

private def signed (z : Int) : Expr :=
  match z with
  | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

private def entryTerm (j n : Nat) (x y : Int) : Expr :=
  mkApp4 (Lean.mkConst ``Raw.mk) (mkRawNatLit j) (mkRawNatLit n) (signed x) (signed y)

private def sheetTerms (p : Sheet) (bits : Nat) : Array Expr := Id.run do
  let ty := Lean.mkConst ``Raw
  let mut rows := #[]
  let den := D / 2^bits
  for t in [0:p.size] do
    let vals := p[t]!
    let mut chunks := #[]
    let mut cells := #[]
    for n in [0:vals.size] do
      let (a,b) := vals[n]!
      if a != 0 || b != 0 then
        let factor : Int := (if t==0 then 1 else 2)*(if n==0 then 1 else 2)
        cells := cells.push (entryTerm t n (a/den*factor) (b/den*factor))
        if cells.size == 128 then
          chunks := chunks.push (listTerm ty cells)
          cells := #[]
    if !cells.isEmpty then chunks := chunks.push (listTerm ty cells)
    rows := rows.push (listTerm (mkApp (Lean.mkConst ``List [.zero]) ty) chunks)
  return rows

elab "quadraticRows%" : term => do
  let (u,q,m,r) := propose angle
  let rows := sheetTerms u 52 ++ sheetTerms q 40 ++ sheetTerms m 40 ++ sheetTerms r 19
  let ty := mkApp (Lean.mkConst ``List [.zero]) (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Raw))
  return listTerm ty rows

noncomputable def words : List (List (List Raw)) := quadraticRows%

noncomputable def wordRow (i : ℕ) : List Raw := (words.getD i []).flatten

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.words
