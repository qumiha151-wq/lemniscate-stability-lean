module
public import Migration.Rolling.Record

@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Numeric

def part (x : Scalar) (z : Int) :=
  positive 703 (tile width (x.deg+1)) z % ((1 <<< width : Nat)-1)

def covered (lim : Nat) (y : Pair) (a b c d : Nat) :=
  (y.1.fits && y.2.fits) && decide
    ((a+b)%((1 <<< width:Nat)-1) + (c+d)%((1 <<< width:Nat)-1) ≤ lim)

theorem read_parts (x : Scalar) :
    x.read = (part x x.val + part x (-x.val)) % ((1 <<< width:Nat)-1) := by
  unfold Scalar.read charge part
  rw [← Nat.add_mod]
  rfl

theorem component (x : Scalar) (a b : Nat)
    (h : part x x.val = a) (g : part x (-x.val) = b) :
    x.read = (a+b) % ((1 <<< width:Nat)-1) := by
  rw [read_parts,h,g]

theorem confirm (lim : Nat) (v y : Pair) (a b c d : Nat)
    (e : v = y) (x1 : part y.1 y.1.val = a) (x2 : part y.1 (-y.1.val) = b)
    (y1 : part y.2 y.2.val = c) (y2 : part y.2 (-y.2.val) = d)
    (h : covered lim y a b c d = true) :
    test lim v = true := by
  unfold covered at h
  rw [e,test,component _ _ _ x1 x2,component _ _ _ y1 y2,h]

theorem introduce (s : Slab) (a : Description) (t : Trace) (x : Plan)
    (v b u c dp q p db r : Pair)
    (e : compute s = x)
    (et : x.report = t) (ef : x.flat = true)
    (e0 : theta a.n a.m QRow.one x = v)
    (e1 : lines a.n a.m AuxRow.plain x.b = b)
    (e2 : theta a.n a.m QRow.two x = u)
    (e3 : a.constant = c)
    (e4 : lines a.n a.m AuxRow.slope x.p = dp)
    (e5 : theta a.n a.m QRow.four x = q)
    (e6 : lines a.n a.m AuxRow.plain x.p = p)
    (e7 : lines a.n a.m AuxRow.slope x.b = db)
    (e8 : rateOf a.n a.m x = r)
    (sq : test a.j (square a.n a.m v b) = true)
    (st : test a.h (tension a.n a.m u b c dp) = true)
    (fo : test a.z (motion a.n a.m a.d v q p db r) = true) :
    a.check (compute s) t := by
  rw [e,Description.check]
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8]
  exact ⟨et,ef,sq,st,fo⟩

end Numeric

end Migration.Rolling

