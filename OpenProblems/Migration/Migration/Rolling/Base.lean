module
@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The mask selecting every other block. It has n blocks of ones. -/
def mask (w n : Nat) : Nat := ((1 <<< (w*(2*n))) - 1) / ((1 <<< w) + 1)

def twist (w n x : Nat) :=
  ((x &&& mask w n) <<< w) + ((x &&& (mask w n <<< w)) >>> w)

/-- The regular masks for depth d are constructed by doubling.
No division by a large alternating block is needed. -/
def stripes (w : Nat) : Nat → Nat
  | 0 => (1 <<< w)-1
  | d+1 =>
    let a := stripes w d
    a + (a <<< (w*(2*2^d)))

def swap (w d x : Nat) :=
  let a := stripes w d
  ((x &&& a) <<< w) + ((x &&& (a <<< w)) >>> w)

/-- Multiply each block by its index. At each step only one mask
and one shift are needed to read a bit of every index. -/
def ramp : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | d+1,w,x => (x &&& (stripes w d <<< w)) + (ramp d (2*w) x <<< 1)

/-- Reverse 2^d blocks of w bits each. -/
def reverse : Nat → Nat → Nat → Nat
  | 0,_,x => x
  | d+1,w,x => reverse d (2*w) (swap w d x)

def back (w n d x : Nat) := reverse d w x >>> (w*(2^d-n))

/-- Replicate one block. -/
def tile (w n : Nat) : Nat := ((1 <<< (w*n))-1)/((1 <<< w)-1)

def offset (w n : Nat) : Nat := tile w n <<< (w-1)

/-- A signed code multiplied slotwise by the index. -/
def weight (w n d : Nat) (x : Int) :=
  let b := offset w n
  (ramp d w (x+b).toNat:Int) - (ramp d w b:Int)

def reflect (w n d : Nat) (x : Int) :=
  let b := offset w n
  (back w n d (x+b).toNat:Int) - (b:Int)

def times (w n d a : Nat) (x : Int) := 2*weight w n d x + a*x

/-- Each input lane starts at bit w*i. We use k+1 low bits in that lane,
with bias 2^k. All higher bits are ignored. -/
def unsigned (w k x i : Nat) :=
    ((x >>> (w*i)) &&& ((1 <<< (k+1))-1))

def extract (w k x i : Nat) : Int := (unsigned w k x i : Int) - 2^k

def read (w n k x : Nat) : Int :=
    let rep := tile w n
    ((x &&& ((rep <<< (k+1))-rep):Nat):Int) - ((rep <<< k:Nat):Int)

def moment (w : Nat) (x : Int) :=
    let b := (((1:Nat) <<< (w-1)):Int)
    (x+b) % (2*b-1) - b

def Window.recover (P B x : Int) := (2*x+P)/(2*P) % B

def energy (w n : Nat) (x rev : Int) : Nat :=
    (Window.recover ((1:Nat) <<< (w*(n-1))) ((1:Nat) <<< w) (x*rev)).toNat

def depth (n : Nat) := Nat.log2 n + 1

structure Packet where
  x : Int
  y : Int

def packet (w n k x : Nat) : Packet :=
  ⟨read w (n+1) k x, read w (n+1) k (x >>> (k+1))⟩

def positive (w r : Nat) (x : Int) :=
  let v := (x+((r <<< w:Nat):Int)).toNat
  let u := (v >>> w) &&& r
  v &&& ((u <<< w)-u)

def charge (w n : Nat) (x : Int) :=
    let r := tile w n
    (positive (w-1) r x + positive (w-1) r (-x)) % ((1 <<< w:Nat)-1)

namespace Packet

def step (p : Packet) (w n a : Nat) : Packet :=
  ⟨-times w (n+1) (depth n) a p.y,times w (n+1) (depth n) a p.x⟩

def order (p : Packet) (w n a : Nat) : Nat → Packet
  | 0 => p
  | j+1 => (order p w n a j).step w n a

def total (p : Packet) (w n : Nat) := charge w (n+1) p.x + charge w (n+1) p.y

def zero (p : Packet) (w : Nat) := 2 * moment w p.x

def energy (p : Packet) (w n : Nat) :=
  let go z := Rolling.energy w (n+1) z (reflect w (n+1) (depth n) z)
  go p.x + go p.y

end Packet

/-- Only the two edges can have a smaller spatial degree. The entries
of q run over 0,...,m-2 and those of b,p over 0,...,m. -/
structure End where
  top : Nat
  x : Nat

structure Slab where
  n : Nat
  m : Nat
  d : Nat
  l : End
  r : End
  q : Nat → Nat
  b : Nat → Nat
  p : Nat → Nat
  u : Nat

abbrev width := 704
abbrev bias := 287

def End.ord (e : End) (j : Nat) := (packet width e.top bias e.x).order width e.top 1 j

def Slab.tail (b : Slab) (i : Nat) : End := ⟨b.n,b.q i⟩
def Slab.mean (b : Slab) (i : Fin (b.m+b.m+1)) := extract 544 543 b.u i

end Migration.Rolling

