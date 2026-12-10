import Migration.InitialMeanFast
import Migration.InitialMeanWitness

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate

def subtable (t:Table) : List Bool→Table
  | []=>t
  | dir::more=>match t with
    | .entry r i=>.entry r i
    | .join _ l r=>if dir then subtable r more else subtable l more

def realAt : ℤ→ℤ→ℤ→ℤ:=fun _ r _=>r
def imagAt : ℤ→ℤ→ℤ→ℤ:=fun _ _ i=>i
def dRealAt : ℤ→ℤ→ℤ→ℤ:=fun k _ i=> -k*i
def dImagAt : ℤ→ℤ→ℤ→ℤ:=fun k r _=>k*r

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate
