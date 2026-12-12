import Migration.MomentRawFacts

/-! Construction of candidate integer witnesses. The generator produces
ordinary lists of raw integer literals. Correctness tests on those literals
are separate kernel proofs. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev G := Int × Int
abbrev Row := Array G
abbrev Sheet := Array Row

def N : Nat := 5400
def D : Int := 2^58
def C : Int := 2*D^2
def width : Nat := 176

def plus (a b : G) : G := (a.1+b.1,a.2+b.2)
def minus (a b : G) : G := (a.1-b.1,a.2-b.2)
def times (a b : G) : G :=
  let p := a.1*b.1
  let q := a.2*b.2
  (p-q,(a.1+a.2)*(b.1+b.2)-p-q)
def mul (n : Int) (a : G) : G := (n*a.1,n*a.2)
def shl (a : G) (n : Nat) : G := (a.1 <<< n, a.2 <<< n)
def shr (a : G) (n : Nat) : G :=
  let b : Int := (1:Int) <<< (n-1)
  ((a.1+b) >>> n, (a.2+b) >>> n)

def allModes (p : Row) (k : Nat) : G :=
  if k<N then
    let z := p[N-k]!
    (z.1,-z.2)
  else p[k-N]!

partial def join (p : Row) (k n : Nat) : G :=
  if n≤1 then allModes p k
  else
    let half := n/2
    plus (join p k half) (shl (join p (k+half) (n-half)) (half*width))

partial def digits (p : G) (n : Nat) (acc : Row) : Row :=
  if n≤1 then acc.push p
  else
    let half := n/2
    let top := shr p (half*width)
    let bottom := minus p (shl top (half*width))
    digits top (n-half) (digits bottom half acc)

def middle (p : G) : Row :=
  let word := shr p (2*N*width)
  let bits := (N+1)*width
  let short := minus word (shl (shr word bits) bits)
  digits short (N+1) #[]

def productAt (p q : Array G) (j : Nat) (same : Bool) : G := Id.run do
  let mut w : G := (0,0)
  for t in [j:21] do
    let i := (t:Int)-10
    let k := (j:Int)-i
    if !same || i≤k then
      let v := times p[i.natAbs]! q[k.natAbs]!
      w := plus w (if same && i != k then mul 2 v else v)
  return w

def nearest (a : Int) (b : Int) := (a+b/2)/b

def rounded (bits : Nat) (z : G) (n : Nat := 1) : G :=
  let den := C*n / 2^bits
  let scale := D / 2^bits
  (nearest z.1 den*scale,nearest z.2 den*scale)

def empty : Sheet := Array.replicate 11 (Array.replicate (N+1) (0,0))

def derivatives (l : List Raw) : Sheet × Sheet × Sheet := Id.run do
  let mut v := empty
  let mut w := empty
  let mut left := empty
  for a in l do
    let t := a.time
    let k := a.space
    let n : Int := k
    let z := mul (if t==0 then 2 else 1) (a.re,a.im)
    v := v.modify t fun row => row.set! k (-n*z.2,n*z.1)
    w := w.modify t fun row => row.set! k (mul (-(n^2)) z)
    left := left.modify t fun row => row.modify k (plus (mul (n^4) z))
    for j in [0:t] do
      if (t-j)%2==1 then
        let add := mul (2^45*t) z
        left := left.modify j fun row => row.modify k (plus add)
  return (v,w,left)

def pack (v : Sheet) : Array G := v.map (fun p => join p 0 (2*N+1))

def propose (l : List Raw) : Sheet × Sheet × Sheet × Sheet := Id.run do
  let (v,w,left) := derivatives l
  let vp := pack v
  let wp := pack w
  let mut u : Sheet := #[]
  for t in [0:11] do
    let vals := middle (mul 2 (productAt vp vp t true))
    u := u.push (vals.map fun z => rounded 52 z)
  let up := pack u
  let mut q : Sheet := #[]
  let mut m : Sheet := #[]
  for t in [0:11] do
    let vals := middle (minus (mul 2 (productAt wp wp t true)) (productAt up up t true))
    m := m.push #[rounded 40 vals[0]!]
    let mut row : Row := #[(0,0)]
    for n in [1:N+1] do
      let z := vals[n]!
      row := row.push (rounded 40 (z.2,-z.1) n)
    q := q.push row
  let qp := pack q
  let mut r : Sheet := #[]
  for t in [0:11] do
    let vals := middle (minus (mul 2 (productAt vp qp t false))
        (mul 5 (productAt up wp t false)))
    let mut row : Row := #[]
    for n in [0:N+1] do
      row := row.push (rounded 19 (minus vals[n]! (mul (2*D) (left[t]!)[n]!)))
    r := r.push row
  return (u,q,m,r)

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
