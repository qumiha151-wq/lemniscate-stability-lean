import Migration.BandTestFinal
import Lean

open Lean Elab Term
namespace MigrationWitness.Wire
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open SpectralCap ProductTest Bigraded
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Binary-to-integer frontend. The resulting declaration must have
a kernel-checkable integer literal for its defining value. -/
private partial def bytes (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 8 then
    Id.run do
      let mut t := 0
      for j in [0:n] do
        t := t + (b[i+j]!.toNat <<< (8*j))
      return t
  else
    let m := n/2
    bytes b i m + (bytes b (i+m) (n-m) <<< (8*m))

elab "angleNat% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  return Lean.mkRawNatLit (bytes b 0 b.size)

def cell (w i a : ℕ) : ℤ :=
  (((a >>> (w*i)) &&& ((1 <<< w)-1)):ℕ) - ((1:ℤ) <<< (w-1))

def readTable : ℕ → ℕ → ℕ → Table
  | 0,_,a => .entry (cell 288 0 a) (cell 288 1 a)
  | k+1,n,a =>
    if n≤1 then .entry (cell 288 0 a) (cell 288 1 a)
    else let j := n/2
         .join (2*j) (readTable k j (a &&& ((1 <<< (576*j)) - 1)))
           (readTable k (n-j) (a >>> (576*j)))

def row (d a i : ℕ) : Table :=
  readTable 13 d ((a >>> (576*d*i)) &&& ((1 <<< (576*d))-1))


/-- All integers are biased by half the range of the corresponding
cell. The two endpoint rows may be shorter than the other rows. -/
def piece (n m left right width : ℕ) (l r q b p mu : ℕ) : Piece n m where
  a := ⟨row left l 0,row right r 0,(List.range (m-1)).map (row (n+1) q)⟩
  b := fun i => row (n+2) b i.val
  p := fun i => row (n+2) p i.val
  μ := fun i => cell 544 i.val mu
  d := width

end MigrationWitness.Wire
