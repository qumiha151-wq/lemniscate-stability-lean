import Migration.FourierSource226Bounds
import Migration.RiccatiPackedProduct

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

/-- The exact radix at a specified digit index, computed by a binary shift. -/
def place (bits n : ℕ) : ℤ := ((1:ℕ) <<< (bits*n) : ℕ)

def add (z w : ℤ×ℤ) : ℤ×ℤ := (z.1+w.1,z.2+w.2)

def stripTerm (bits K : ℕ) (s : Spec) (a : Raw) : ℤ×ℤ :=
  let g:=a.numerator s
  let p:=place bits (K+a.space)
  let m:=if a.space=0 then 0 else place bits (K-a.space)
  (nearest s.divisor g.1*(p+m), nearest s.divisor g.2*(p-m))

def strip (bits K j : ℕ) (s : Spec) (l : List Raw) : ℤ×ℤ :=
  l.foldr (fun a z=>if a.time=j then add (stripTerm bits K s a) z else z) (0,0)

def temporal (bits S T j : ℕ) (z : ℤ×ℤ) : ℤ×ℤ :=
  let u:=place bits ((T+j)*S)+(if j=0 then 0 else place bits ((T-j)*S))
  (u*z.1,u*z.2)

def fieldPack (bits S T K : ℕ) (s : Spec) (l : List Raw) : ℤ×ℤ :=
  (List.range (T+1)).foldr (fun j z=>add (temporal bits S T j (strip bits K j s l)) z) (0,0)

/-- Packed real and imaginary parts of F(db+c)-ba after the common
shift of twice the one-field shift; division by F² recovers the cross residual. -/
def crossValue (F shift : ℤ) (db c b a : ℤ×ℤ) : ℤ×ℤ :=
  (F*shift*(db.1+c.1)-(b.1*a.1-b.2*a.2),F*shift*(db.2+c.2)-(b.1*a.2+b.2*a.1))

def bias (bits depth : ℕ) : ℕ :=
  ((1:ℕ) <<< (bits-1))*(((1:ℕ) <<< (bits*2^depth))-1)/(((1:ℕ) <<< bits)-1)

def readNorm (bits : ℕ) : ℕ → ℕ → ℕ
  | 0,z => ((z:ℤ)-((1:ℕ) <<< (bits-1) : ℕ)).natAbs
  | d+1,z =>
    let shift:=bits*2^d
    let block:=(1:ℕ) <<< shift
    readNorm bits d (z%block)+readNorm bits d (z >>> shift)

def norm (bits depth : ℕ) (z : ℤ) : ℕ :=
  readNorm bits depth ((z+(bias bits depth:ℤ)).toNat)

open Source226 in
def concrete : ℤ×ℤ :=
  let p:=fieldPack 128 433 4 108
  crossValue F (place 128 1840) (p dbSpec witnessB) (p cSpec witnessC)
    (p bSpec witnessB) (p aSpec witnessA)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_cross_integer :
    40*F^2*(norm 128 13 concrete.1+norm 128 13 concrete.2)=Source226.certifiedRow.normX := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.exact_cross_integer
