module
public import Migration.Rolling.Numbers

@[expose] public section

namespace Migration.Rolling
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Numeric

structure Aligned where
  off : Nat
  pair : Pair

def Aligned.add (p q : Aligned) : Aligned :=
  let k := min p.off q.off
  ⟨k,plus (shift width (p.off-k) p.pair) (shift width (q.off-k) q.pair)⟩
def Aligned.read (a : Aligned) := shift width a.off a.pair

structure Bundle where
  bounds : Pair
  high : Aligned
  low : Aligned
  mid : Aligned

namespace Bundle
def value (p : Bundle) :=
  attach p.bounds (plus (plus p.high.read p.low.read) p.mid.read)
def add (p q : Bundle) : Bundle :=
  ⟨plus p.bounds q.bounds,p.high.add q.high,p.low.add q.low,p.mid.add q.mid⟩
def nil : Bundle := ⟨val 0,⟨0,val 0⟩,⟨0,val 0⟩,⟨0,val 0⟩⟩
def both (d m j : Nat) (p : Pair) : Bundle :=
  ⟨wave 0 d m j (erase p),⟨d*(m+j),p⟩,⟨d*(m-j),p⟩,⟨0,val 0⟩⟩
def extra (d m j : Nat) (p : Pair) : Bundle :=
  let a := scale 4 p
  let b := neg a
  let z := erase p
  ⟨scale 4 (sub (wave 0 d m (j+2) z) (wave 0 d m (parity j) z)),
    ⟨d*(m+(j+2)),a⟩,⟨d*(m-(j+2)),a⟩,
    Aligned.add ⟨d*(m+parity j),b⟩ ⟨d*(m-parity j),b⟩⟩
end Bundle

/-- Fuel-bounded divide and conquer. The singleton clause avoids shifts
at the leaves. The default branch is never taken at the supplied depth. -/
def tree : Nat → List Bundle → Bundle
  | 0,xs => xs.headD Bundle.nil
  | r+1,xs =>
    if xs.length ≤ 1 then xs.headD Bundle.nil
    else let j := xs.length / 2
         (tree r (xs.take j)).add (tree r (xs.drop j))

def sum {n : Nat} (f : Fin n → Bundle) :=
  (tree n (List.ofFn f)).value

def lineData {r : Nat} (d : Nat) (f : Fin (r+1) → Pair) :=
  plus (delay width d r (f 0)) (sum (fun i : Fin r => Bundle.both d r (i.val+1) (f i.succ)))

def step (d m : Nat) (p : Pair) : Nat → Pair
  | 0 => scale 0 (delay 0 d m p)
  | 1 => delay 0 d m p
  | j+2 => plus (step d m p j) (wave 0 d m (j+1) p)

def change (d m j : Nat) (p : Pair) :=
  scale (-16) (sub (scale (j+2:Nat) (step d m p (j+2)))
    (scale (parity j) (step d m p (parity j))))

structure State where
  lo : Pair
  hi : Pair
  constant : Pair
  rows : List Bundle

def sweep (d m : Nat) : Nat → List Pair → State
  | _,[] => ⟨val 0,val 0,val 0,[]⟩
  | k,p::ps =>
    let s := sweep d m (k+1) ps
    let t := plus s.hi (scale (-16*(k+2:Nat):Int) p)
    ⟨t,s.lo,plus s.constant (scale (16*(parity k):Int) p),
      (Bundle.both d m (k+1) t) :: s.rows⟩

def bounds (d m : Nat) : Nat → List Pair → Pair
  | _,[] => val 0
  | k,p::ps => plus (bounds d m (k+1) ps) (change d m k (erase p))

def rate (d m : Nat) (xs : List Pair) :=
  let z := sweep d m 0 xs
  attach (bounds d m 0 xs) (plus (delay width d m (plus z.hi z.constant))
    (tree z.rows.length z.rows).value)

end Numeric

end Migration.Rolling

