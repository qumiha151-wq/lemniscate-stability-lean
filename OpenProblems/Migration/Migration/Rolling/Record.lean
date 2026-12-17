module
public import Migration.Rolling.Residual

@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Numeric

/-- The part of one trace row needed by the estimates at the two ends
of the angle interval. All values are exact, including the energy. -/
structure Detail where
  a : Int
  b : Int
  c : Int
  d : Int
  one : Nat
  three : Nat
  energy : Nat
  deriving Inhabited

def detail (e : End) : Detail :=
  let v := e.ord
  ⟨(v 0).zero width,(v 1).zero width,(v 2).zero width,(v 3).zero width,
    (v 1).total width e.top,(v 3).total width e.top,(v 2).energy width e.top⟩

structure QRow where
  zero : Pair
  one : Pair
  two : Pair
  four : Pair
  obs : Detail

structure AuxRow where
  plain : Pair
  slope : Pair
  trace : Int
  center : Int

def qrow (e : End) (n : Nat) : QRow :=
  ⟨item e n 0,item e n 1,item e n 2,item e n 4,detail e⟩

def auxrow (x n : Nat) : AuxRow :=
  let v := field n x 0
  ⟨row v (n+1) (n+1) 0,row (field n x 1) (n+1) (n+1) 0,
    v.zero width,extract width bias x 0⟩

structure Plan where
  left : QRow
  right : QRow
  q : List QRow
  b : List AuxRow
  p : List AuxRow

def compute (s : Slab) : Plan :=
  ⟨qrow s.l s.n,qrow s.r s.n,
    List.ofFn (fun i : Fin (s.m-1) => qrow (s.tail i) s.n),
    List.ofFn (fun i : Fin (s.m+1) => auxrow (s.b i) s.n),
    List.ofFn (fun i : Fin (s.m+1) => auxrow (s.p i) s.n)⟩

def zeroQ : QRow := ⟨val 0,val 0,val 0,val 0,default⟩
def zeroAux : AuxRow := ⟨val 0,val 0,0,0⟩

def Plan.qAt (x : Plan) (i : Nat) := x.q[i]?.getD zeroQ
def auxAt (xs : List AuxRow) (i : Nat) := xs[i]?.getD zeroAux

def theta (n m : Nat) (f : QRow → Pair) (x : Plan) :=
  let d := W n
  plus (plus (edge d m (-1) (f x.left)) (edge d m 1 (f x.right)))
    (sum (fun i : Fin (m-1) => Bundle.extra d m i (f (x.qAt i))))
def rateOf (n m : Nat) (x : Plan) :=
  let d := W n
  plus (scale 4 (delay width d m (sub x.left.zero x.right.zero)))
    (rate d m (List.ofFn (fun i : Fin (m-1) => (x.qAt i).zero)))
def lines (n m : Nat) (f : AuxRow → Pair) (xs : List AuxRow) :=
  lineData (W n) (fun i : Fin (m+1) => f (auxAt xs i))

structure Trace where
  q : List Detail
  p : List Int

def Plan.report (x : Plan) : Trace := ⟨x.q.map QRow.obs,x.p.map AuxRow.trace⟩
def Plan.flat (x : Plan) := x.p.all (fun a => decide (a.center = 0))

/-- Public interface. The high-degree interior polynomials are local
witnesses. The trace and the two boundary rows are kept for gluing. -/
structure Description where
  n : Nat
  m : Nat
  d : Nat
  l : End
  r : End
  u : Nat
  j : Nat
  h : Nat
  z : Nat

def Description.withData (d : Description) (q b p : Nat → Nat) : Slab :=
  ⟨d.n,d.m,d.d,d.l,d.r,q,b,p,d.u⟩

def Description.constant (d : Description) :=
  lineData (W d.n) (fun i : Fin (d.m+d.m+1) =>
    val (extract 544 543 d.u i))

def Description.check (a : Description) (x : Plan) (t : Trace) : Prop :=
  let v := theta a.n a.m QRow.one x
  let b := lines a.n a.m AuxRow.plain x.b
  x.report = t ∧ x.flat = true ∧
  test a.j (square a.n a.m v b) = true ∧
  test a.h (tension a.n a.m (theta a.n a.m QRow.two x) b a.constant
    (lines a.n a.m AuxRow.slope x.p)) = true ∧
  test a.z (motion a.n a.m a.d v (theta a.n a.m QRow.four x)
    (lines a.n a.m AuxRow.plain x.p) (lines a.n a.m AuxRow.slope x.b)
    (rateOf a.n a.m x)) = true

def Description.Valid (d : Description) (t : Trace) : Prop :=
  ∃ q b p, d.check (compute (d.withData q b p)) t

end Numeric

end Migration.Rolling

