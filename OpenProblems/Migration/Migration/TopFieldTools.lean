import Migration.CrossRawQuartic226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

open Lean Elab Term

private def decodeSpatialRow (bits : Nat) (s : String) : TermElabM Int := do
  let mut value : Int := 0
  let radix : Int := (1 : Nat) <<< bits
  for word in (s.splitOn " ").reverse do
    let some z := word.toInt? | throwError "invalid signed coefficient"
    value := value * radix + z
  return value

elab "signedRow% " bits:num data:str : term => do
  return mkIntLit (← decodeSpatialRow bits.getNat data.getString)

/-- A fast candidate literal. Its agreement with the raw field packing is proved
    in each source module using the checked time-strip equalities. -/
elab "symmRows% " bits:num stride:num time:num data:str : term => do
  let b := bits.getNat
  let s := stride.getNat
  let t := time.getNat
  let mut value : Int := 0
  let rows := data.getString.splitOn ";"
  unless rows.length == t+1 do throwError "incorrect row count"
  for (row,j) in rows.zipIdx do
    let z ← decodeSpatialRow b row
    let upper : Nat := 1 <<< (b * ((t + j) * s))
    let lower : Nat := if j == 0 then 0 else 1 <<< (b * ((t - j) * s))
    value := value + z * ((upper + lower : Nat) : Int)
  return mkIntLit value

example : (signedRow% 4 "-3 2") = (29 : ℤ) := by decide +kernel
example : (symmRows% 4 2 1 "-3 2;4") = (29*256+4*(1+256^2) : ℤ) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
