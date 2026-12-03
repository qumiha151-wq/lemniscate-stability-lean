import Migration.CrossRawQuadratic226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Lean Elab Term

/-- Elaborates a candidate integer numeral only. Each identity using that
numeral is checked independently by Lean's kernel. Exponents are separated
from coefficients to allow sparse zero padding. -/
elab "radixInt% " bits:num entries:str : term => do
  let mut value : Int := 0
  for token in entries.getString.splitOn " " do
    if !token.isEmpty then
      let [index, coeff] := token.splitOn "," | throwError "expected index,coefficient"
      let some k := index.toNat? | throwError "invalid frequency index"
      let some c := coeff.toInt? | throwError "invalid integer coefficient"
      value := value + c * Int.ofNat ((1:Nat) <<< (bits.getNat*k))
  match value with
  | .ofNat n => return mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => return mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Concatenating radix digit blocks preserves the sum of the signed
absolute coefficients when the low block fits its allocated width. -/
theorem norm_block_join (b d l r : ℕ) (hl : l < 2^(b*2^d)) :
    readNorm b (d+1) (l + (r <<< (b*2^d))) =
      readNorm b d l + readNorm b d r := by
  simp only [readNorm, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
