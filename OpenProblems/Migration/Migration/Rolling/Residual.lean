module
public import Migration.Rolling.Sum

@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Numeric

def item (e : End) (n j : Nat) := row (e.ord j) e.top n 1
def angle (b : Slab) (j : Nat) :=
  let d := W b.n
  plus (plus (edge d b.m (-1) (item b.l b.n j))
    (edge d b.m 1 (item b.r b.n j)))
    (sum (fun i : Fin (b.m-1) =>
      Bundle.extra d b.m i (item (b.tail i) b.n j)))
def speed (b : Slab) :=
  let d := W b.n
  plus (scale 4 (delay width d b.m (sub (item b.l b.n 0) (item b.r b.n 0))))
    (rate d b.m (List.ofFn (fun i : Fin (b.m-1) => item (b.tail i) b.n 0)))

def field (n x j : Nat) := (packet width (n+1) bias x).order width (n+1) 0 j
def even (b : Slab) (f : Nat → Nat) (j : Nat) :=
  lineData (W b.n) (fun i : Fin (b.m+1) => row (field b.n (f i) j) (b.n+1) (b.n+1) 0)
def scalar (b : Slab) := lineData (W b.n) (fun i => val (b.mean i))

def align (n j k : Nat) := shift width (j+W n*k)
def A : Nat := 4*2^257

def square (n m : Nat) (v b : Pair) :=
  sub (diagonal v) (scale A (align n n m b))
def tension (n m : Nat) (u b c dp : Pair) :=
  sub (sub (sub (scale 2 (align n 1 0 (diagonal u))) (diagonal b))
    (scale 16 (align n (2*n+2) 0 c))) (scale (2*(A:Int)) (align n (n+1) m dp))
def motion (n m d : Nat) (v q p db t : Pair) :=
  plus (scale (4*2^50*(A:Int)) (align n (n+1) m t))
    (scale d (sub (joint v (sub (scale 4 p) (scale 5 db)))
      (scale (4*(A:Int)) (align n (n+1) m q))))

def sq (b : Slab) (lim : Nat) :=
  test lim (square b.n b.m (angle b 1) (even b b.b 0))
def stress (b : Slab) (lim : Nat) :=
  test lim (tension b.n b.m (angle b 2) (even b b.b 0) (scalar b) (even b b.p 1))
def force (b : Slab) (lim : Nat) :=
  test lim (motion b.n b.m b.d (angle b 1) (angle b 4) (even b b.p 0) (even b b.b 1)
    (speed b))
end Numeric

end Migration.Rolling

