import Migration.FourierBucketInspection

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Lean Elab Term

/-- Every frequency and both signed coordinates are written in decimal. The term
elaborator builds the corresponding ordinary list of original input coefficients. -/
elab "rawSlice% " time:num entries:str : term => do
  let intExpr (z : Int) := match z with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let ty : Expr := Lean.mkConst ``Raw
  let mut result:=mkApp (mkConst ``List.nil [.zero]) ty
  for token in (entries.getString.splitOn " ").reverse do
    unless token.isEmpty do
      let [i,r,s]:=token.splitOn "," | throwError "expected frequency,real,imaginary"
      let some i:=i.toNat? | throwError "invalid spatial frequency"
      let some r:=r.toInt? | throwError "invalid real coordinate"
      let some s:=s.toInt? | throwError "invalid imaginary coordinate"
      let a:=mkApp4 (mkConst ``Raw.mk) (mkRawNatLit time.getNat) (mkRawNatLit i) (intExpr r) (intExpr s)
      result:=mkApp3 (mkConst ``List.cons [.zero]) ty a result
  return result

theorem inspected_append_true {j T K : ℕ} {x y : List Raw}
    (hx : inspected j T K x=true) (hy : inspected j T K y=true) :
    inspected j T K (x++y)=true := by
  simp only [inspected_append,hx,hy,Bool.true_and]

theorem inspected_cons_true {j T K : ℕ} {x : List Raw} {xs : List (List Raw)}
    (hx : inspected j T K x=true) (hs : inspectedBuckets T K (j+1) xs=true) :
    inspectedBuckets T K j (x::xs)=true := Bool.and_eq_true_iff.mpr ⟨hx,hs⟩

example : (rawSlice% 4 "0,-12,0 3,7,-5")=[⟨4,0,-12,0⟩,⟨4,3,7,-5⟩] := rfl

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.inspected_append_true
