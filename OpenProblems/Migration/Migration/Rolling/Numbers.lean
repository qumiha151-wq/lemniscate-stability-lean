module
public import Migration.Rolling.Base

@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/- Elementary arithmetic in the integer verifier. Keeping these operations
free of analytic imports makes it possible to check a piece on its own. -/
namespace Numeric

structure Scalar where
  deg : Nat
  cap : Nat
  val : Int

abbrev Pair := Scalar × Scalar

namespace Scalar

def number (z : Int) : Scalar := ⟨0,z.natAbs,z⟩
def add (p q : Scalar) : Scalar := ⟨max p.deg q.deg,p.cap+q.cap,p.val+q.val⟩
def neg (p : Scalar) : Scalar := ⟨p.deg,p.cap,-p.val⟩
def shift (w k : Nat) (p : Scalar) : Scalar := ⟨p.deg+k,p.cap,p.val <<< (w*k)⟩
def scale (z : Int) (p : Scalar) : Scalar := ⟨p.deg,(p.deg+1)*(z.natAbs*p.cap),z*p.val⟩
def cost (p q : Scalar) := (p.deg+q.deg+1)*(p.cap*q.cap)
def fits (p : Scalar) := decide ((p.deg+1)*p.cap < 2^703)
def read (p : Scalar) := charge width (p.deg+1) p.val
end Scalar

def val (z : Int) : Pair := (Scalar.number z,Scalar.number 0)
def plus (p q : Pair) : Pair := (p.1.add q.1,p.2.add q.2)
def neg (p : Pair) : Pair := (p.1.neg,p.2.neg)
def sub (p q : Pair) : Pair := plus p (neg q)
def scale (z : Int) (p : Pair) : Pair := (p.1.scale z,p.2.scale z)
def shift (w k : Nat) (p : Pair) : Pair := (p.1.shift w k,p.2.shift w k)
def attach (p q : Pair) : Pair :=
  (⟨p.1.deg,p.1.cap,q.1.val⟩,⟨p.2.deg,p.2.cap,q.2.val⟩)
def erase (p : Pair) : Pair := attach p (val 0)

def row (p : Packet) (n m a : Nat) : Pair :=
  let r := charge width (n+1) p.x
  let i := charge width (n+1) p.y
  let go x := reflect width (n+1) (depth n) x <<< (width*(m-n))
  plus (shift width (m+a) (⟨n,r,p.x⟩,⟨n,i,p.y⟩)) (⟨m,r,go p.x⟩,⟨m,i,-go p.y⟩)

def W (n : Nat) := 4*n+5
def parity (j : Nat) := if j%2 = 0 then 0 else 1
def delay (w d k : Nat) : Pair → Pair := shift w (d*k)
def wave (w d m j : Nat) (p : Pair) := plus (delay w d (m+j) p) (delay w d (m-j) p)
def edge (d m : Nat) (z : Int) (p : Pair) :=
  plus (scale 2 (delay width d m p)) (scale z (wave width d m 1 p))

def merge (p q : Pair) (a b : Int) : Pair :=
  (⟨max (p.1.deg+q.1.deg) (p.2.deg+q.2.deg),p.1.cost q.1+p.2.cost q.2,a⟩,
    ⟨max (p.1.deg+q.2.deg) (p.2.deg+q.1.deg),p.1.cost q.2+p.2.cost q.1,b⟩)

def diagonal (p : Pair) : Pair :=
  let a := p.1.val
  let b := p.2.val
  merge p p ((a+b)*(a-b)) (2*(a*b))

def joint (p q : Pair) : Pair :=
  let a := p.1.val
  let b := p.2.val
  let c := q.1.val
  let d := q.2.val
  let x := a*c
  let y := b*d
  merge p q (x-y) ((a+b)*(c+d)-x-y)

def test (lim : Nat) (p : Pair) :=
  (p.1.fits && p.2.fits) && decide (p.1.read + p.2.read ≤ lim)

end Numeric

end Migration.Rolling

