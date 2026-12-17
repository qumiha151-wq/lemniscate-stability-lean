module
public import Migration.Rolling.Witness
public meta import Migration.Rolling.Witness
public import Migration.Rolling.Reader
public meta import Migration.Rolling.Reader

open Lean Meta Elab Term
open Migration.Rolling.Numeric
namespace Migration.Rolling.High
open Migration.Rolling.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536

public theorem joinedPair (u v : Pair) (p : u.1 = v.1) (q : u.2 = v.2) : u = v :=
  Prod.ext p q

public meta section

def left (x : Expr) := mkApp3 (mkConst ``Prod.fst [0,0]) (mkConst ``Scalar) (mkConst ``Scalar) x
def right (x : Expr) := mkApp3 (mkConst ``Prod.snd [0,0]) (mkConst ``Scalar) (mkConst ``Scalar) x

def note (s : String) : MetaM Unit := do
  let tm ← IO.monoMsNow
  let mod := (← getEnv).mainModule.toString
  IO.FS.withFile ("trace/" ++ mod ++ ".timing") .append fun f => f.putStrLn s!"{tm} {s}"

def pairCheck (split : Bool) (e y : Expr) : MetaM Expr := do
  if !split then return ← certify e y
  let h ← certify (left e) (left y)
  let g ← certify (right e) (right y)
  save (← mkEq e y) (mkApp4 (mkConst ``joinedPair) e y h g)

def yes (b : Expr) := certify b (mkConst ``Bool.true)

def partExpr (x : Expr) (v : Scalar) (neg : Bool) : MetaM (Expr × Expr) := do
  let z := if neg then -v.val else v.val
  let lit := mkRawNatLit (part v z)
  let pr ← certify (mkApp2 (mkConst ``part) x (intLit z)) lit
  return (lit,pr)

def testProof (lim e : Expr) (y : Unit → Pair) (split : Bool) : MetaM Expr := do
  let a := mkApp2 (mkConst ``test) lim e
  if !split then return ← yes a
  let p := y ()
  let t := pairLit p
  note "product input"
  let he ← pairCheck (p.1.deg > 1240000) e t
  note "product checked"
  let (i,hi) ← partExpr (scalarLit p.1) p.1 false
  let (j,hj) ← partExpr (scalarLit p.1) p.1 true
  let (k,hk) ← partExpr (scalarLit p.2) p.2 false
  let (l,hl) ← partExpr (scalarLit p.2) p.2 true
  let p0 ← yes (mkAppN (mkConst ``covered) #[lim,t,i,j,k,l])
  let pf := mkAppN (mkConst ``confirm) #[lim,e,t,i,j,k,l,he,hi,hj,hk,hl,p0]
  save (← mkEq a (mkConst ``Bool.true)) pf

def emit (stage : String) (t : Nat) : MetaM Nat := do
  let n ← IO.monoMsNow
  note stage
  IO.println s!"{stage} {n-t}ms"
  (← IO.getStdout).flush
  return n

def verify (se de te : Expr) (s : Slab) (a : Description) : MetaM Expr := do
  note "computed inputs"
  let tt ← IO.monoMsNow
  let (e,x) ← planProof se s
  let xe := (← inferType e).appArg!
  let n := mkRawNatLit a.n
  let m := mkRawNatLit a.m
  let d := mkRawNatLit a.d
  let et ← certify (mkApp (mkConst ``Plan.report) xe) te
  let ef ← yes (mkApp (mkConst ``Plan.flat) xe)
  let tt ← emit "rows" tt
  let th (f : Name) := mkApp4 (mkConst ``theta) n m (mkConst f) xe
  let lo (k f : Name) := mkApp4 (mkConst ``lines) n m (mkConst f) (mkApp (mkConst k) xe)
  let split := a.n*a.m > 22000
  let savePair (f : Expr) (p : Pair) : MetaM (Expr × Expr) := do
    let z := pairLit p
    note "series input"
    let h ← pairCheck (a.n * a.m > 55000 || p.1.deg > 880000) f z
    return (z,h)
  let v := theta a.n a.m QRow.one x
  let (y0,e0) ← savePair (th ``QRow.one) v
  let b := lines a.n a.m AuxRow.plain x.b
  let (y1,e1) ← savePair (lo ``Plan.b ``AuxRow.plain) b
  let tt ← emit "angle and square series" tt
  let sq ← testProof (mkRawNatLit a.j) (mkApp4 (mkConst ``square) n m y0 y1)
    (fun _ => square a.n a.m v b) split
  let tt ← emit "first test" tt
  let u := theta a.n a.m QRow.two x
  let (y2,e2) ← savePair (th ``QRow.two) u
  let (y3,e3) ← savePair (mkApp (mkConst ``Description.constant) de) a.constant
  let dp := lines a.n a.m AuxRow.slope x.p
  let (y4,e4) ← savePair (lo ``Plan.p ``AuxRow.slope) dp
  let tt ← emit "stress series" tt
  let st ← testProof (mkRawNatLit a.h) (mkAppN (mkConst ``tension) #[n,m,y2,y1,y3,y4])
    (fun _ => tension a.n a.m u b a.constant dp) split
  let tt ← emit "second test" tt
  let q := theta a.n a.m QRow.four x
  let (y5,e5) ← savePair (th ``QRow.four) q
  let p := lines a.n a.m AuxRow.plain x.p
  let (y6,e6) ← savePair (lo ``Plan.p ``AuxRow.plain) p
  let db := lines a.n a.m AuxRow.slope x.b
  let (y7,e7) ← savePair (lo ``Plan.b ``AuxRow.slope) db
  let r := rateOf a.n a.m x
  let (y8,e8) ← savePair (mkApp3 (mkConst ``rateOf) n m xe) r
  let tt ← emit "motion series" tt
  let fo ← testProof (mkRawNatLit a.z) (mkAppN (mkConst ``motion) #[n,m,d,y0,y5,y6,y7,y8])
    (fun _ => motion a.n a.m a.d v q p db r) split
  let tt ← emit "third test" tt
  let pf := mkAppN (mkConst ``introduce) #[se,de,te,xe,y0,y1,y2,y3,y4,y5,y6,y7,y8,
    e,et,ef,e0,e1,e2,e3,e4,e5,e6,e7,e8,sq,st,fo]
  let r ← save (mkApp3 (mkConst ``Description.check) de (mkApp (mkConst ``compute) se) te) pf
  let _ ← emit "joined" tt
  return r

end

elab "check_high% " se:term:max de:term:max te:term:max : term => do
  let se ← instantiateMVars (← elabTermEnsuringType se (some (mkConst ``Slab)))
  let de ← instantiateMVars (← elabTermEnsuringType de (some (mkConst ``Description)))
  let te ← instantiateMVars (← elabTermEnsuringType te (some (mkConst ``Trace)))
  let s ← unsafe Meta.evalExpr Slab (mkConst ``Slab) se
  let a ← unsafe Meta.evalExpr Description (mkConst ``Description) de
  verify se de te s a

end Migration.Rolling.High
