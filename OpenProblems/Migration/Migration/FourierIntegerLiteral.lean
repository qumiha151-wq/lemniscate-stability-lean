import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Lean Meta Elab Term

/-- Evaluate a closed integer to construct a candidate literal. Each use in a
certificate is accompanied by a kernel proof equating it with the original term. -/
elab "closedInt% " t:term:max : term => do
  let e ← elabTermEnsuringType t (mkConst ``Int)
  synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr Int (mkConst ``Int) (← instantiateMVars e)
  match v with
  | .ofNat n => return mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => return mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

example : (closedInt% ((place 192 19-12345)*(place 192 13+571)))=
    (place 192 19-12345)*(place 192 13+571) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
