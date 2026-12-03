import Migration.CrossRawQuartic226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

open Lean Elab Term

private def joinWords (bits : Nat) (xs : Array Nat) : Nat → Nat → Nat
  | 0, i => xs[i]!
  | d+1, i =>
      let n := 2^d
      joinWords bits xs d i + (joinWords bits xs d (i+n) <<< (bits*n))

/-- Elaborate centered decimal words into an ordinary natural-number literal.
    All mathematical identities involving the result are checked separately. -/
elab "centeredWords% " bits:num depth:num data:str : term => do
  let b := bits.getNat
  let d := depth.getNat
  let w : Int := (1 : Nat) <<< (b-1)
  let mut words : Array Nat := #[]
  for t in data.getString.splitOn " " do
    let some z := t.toInt? | throwError "invalid decimal word"
    unless -w ≤ z && z < w do throwError "centered word outside digit range"
    words := words.push (z+w).toNat
  unless words.size == 2^d do throwError "incorrect digit count"
  return mkRawNatLit (joinWords b words d 0)

example : (centeredWords% 4 2 "-8 0 2 7") = 0xfa80 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
