module
public import Migration.Rolling.Record
public meta import Migration.Rolling.Record
public meta import Lean

open Lean Meta Elab Term
open Migration.Rolling.Numeric
namespace Migration.Rolling.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Binary literals are suggestions. Each fact about a literal is
established separately in the kernel. -/
private meta partial def bytes (b : ByteArray) (i n : Nat) : Nat :=
  if n == 8 then (b.extract i (i+8)).toUInt64LE!.toNat
  else if n < 8 then
    Id.run do
      let mut t := 0
      for j in [0:n] do t := t + (b[i+j]!.toNat <<< (8*j))
      return t
  else
    let m := if n < 16 then 8 else 8*(n/16)
    bytes b i m + (bytes b (i+m) (n-m) <<< (8*m))

elab "wide% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  return mkRawNatLit (bytes b 0 b.size)

public meta section

def intLit (x : Int) :=
  if x < 0 then mkApp (mkConst ``Int.negSucc) (mkRawNatLit (x.natAbs-1))
  else mkApp (mkConst ``Int.ofNat) (mkRawNatLit x.natAbs)

def scalarLit (v : Scalar) :=
  mkApp3 (mkConst ``Scalar.mk) (mkRawNatLit v.deg) (mkRawNatLit v.cap) (intLit v.val)
def pairLit (p : Pair) :=
  mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Scalar) (mkConst ``Scalar)
    (scalarLit p.1) (scalarLit p.2)
def detailLit (v : Detail) :=
  mkAppN (mkConst ``Detail.mk) #[intLit v.a,intLit v.b,intLit v.c,intLit v.d,
    mkRawNatLit v.one,mkRawNatLit v.three,mkRawNatLit v.energy]
def qLit (r : QRow) :=
  mkAppN (mkConst ``QRow.mk) #[pairLit r.zero,pairLit r.one,pairLit r.two,pairLit r.four,
    detailLit r.obs]
def auxLit (r : AuxRow) :=
  mkApp4 (mkConst ``AuxRow.mk) (pairLit r.plain) (pairLit r.slope) (intLit r.trace)
    (intLit r.center)
def endLit (e : End) := mkApp2 (mkConst ``End.mk) (mkRawNatLit e.top) (mkRawNatLit e.x)

def save (ty proof : Expr) : MetaM Expr := do
  let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty proof
  return mkConst n

/-- The returned equality uses only reflexivity. If a proposed value is
wrong, registration of this lemma must fail. -/
def certify (e v : Expr) : MetaM Expr := do
  save (← mkEq e v) (← mkEqRefl v)

def combine (f : Expr) (proofs : Array Expr) : MetaM Expr := do
  let mut r ← mkEqRefl f
  for p in proofs do r ← mkCongr r p
  return r

def listProof (ty : Expr) (hs : Array Expr) : MetaM Expr := do
  let mut r ← mkEqRefl (mkApp (mkConst ``List.nil [0]) ty)
  let c := mkApp (mkConst ``List.cons [0]) ty
  for h in hs.reverse do
    r ← combine c #[h,r]
  return r

def planProof (e : Expr) (s : Slab) : MetaM (Expr × Plan) := do
  let tm ← IO.monoMsNow
  let x := compute s
  let n := mkRawNatLit s.n
  let mid ← IO.monoMsNow
  let q (a : End) (v : QRow) := certify (mkApp2 (mkConst ``qrow) (endLit a) n) (qLit v)
  let l ← q s.l x.left
  let r ← q s.r x.right
  let mut qhs := #[]
  for a in x.q, i in [:s.m-1] do
    qhs := qhs.push (← q (s.tail i) a)
  let qs ← listProof (mkConst ``QRow) qhs
  let aux (f : Nat → Nat) (ys : List AuxRow) : MetaM Expr := do
    let mut hs := #[]
    for a in ys, i in [:s.m+1] do
      hs := hs.push (← certify (mkApp2 (mkConst ``auxrow) (mkRawNatLit (f i)) n) (auxLit a))
    listProof (mkConst ``AuxRow) hs
  let bs ← aux s.b x.b
  let ps ← aux s.p x.p
  let pf ← combine (mkConst ``Plan.mk) #[l,r,qs,bs,ps]
  let tgt := (← inferType pf).appArg!
  let h ← save (← mkEq (mkApp (mkConst ``compute) e) tgt) pf
  IO.println s!"checked rows {mid-tm} {(← IO.monoMsNow)-mid}"
  return (h,x)

end

elab "record_rows% " term:term : term => do
  let e ← elabTermEnsuringType term (some (mkConst ``Slab))
  let e ← instantiateMVars e
  let s ← unsafe Meta.evalExpr Slab (mkConst ``Slab) e
  return (← planProof e s).1

end Migration.Rolling.Replay
