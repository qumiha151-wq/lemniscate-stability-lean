import Migration.FourierRawData

namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- The low bit distinguishes nonnegative coordinates from negative ones. -/
def signedFromBits (x : Nat) : Int :=
  if x &&& 1 = 0 then Int.ofNat (x >>> 1) else Int.negSucc (x >>> 1)

/-- The four integer widths are fixed for one source array. Each block contains
successive time, space, real and imaginary coordinate words, least significant first. -/
structure WordWidths where
  t : Nat
  k : Nat
  r : Nat
  i : Nat

def WordWidths.unpack (w : WordWidths) : Nat → Nat → List Raw
  | 0,_ => []
  | n+1,bits =>
    let k := bits >>> w.t
    let r := k >>> w.k
    let i := r >>> w.r
    ⟨bits &&& (2^w.t-1), k &&& (2^w.k-1),
      signedFromBits (r &&& (2^w.r-1)), signedFromBits (i &&& (2^w.i-1))⟩
      :: w.unpack n (i >>> w.i)

def unpackBlocks (w : WordWidths) (a : List (Nat × Nat)) : List Raw :=
  a.flatMap fun z => w.unpack z.1 z.2

end MigrationGeometry.NormalJacobi.Rounding.Input
