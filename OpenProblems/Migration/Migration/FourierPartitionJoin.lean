import Migration.FourierDigitPartition

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
theorem partition_pair (b leaf n : ℕ) (z l r : ℤ) (u v total : ℕ)
    (hl : lowPart b (leaf+n) z=l) (hr : highPart b (leaf+n) z=r)
    (left : partitionMass b leaf n l=u) (right : partitionMass b leaf n r=v)
    (sum : u+v=total) : partitionMass b leaf (n+1) z=total := by
  change partitionMass b leaf n (lowPart b (leaf+n) z)+partitionMass b leaf n (highPart b (leaf+n) z)=_
  rw [hl,hr,left,right,sum]

theorem partition_finish (b leaf n : ℕ) (z t : ℤ) (total : ℕ) (hb : 0<b) (eq : z=t)
    (hash : partitionMass b leaf n t=total) (small : norm b (leaf+n) z<offset b) :
    fastNorm b (leaf+n) z=total := by
  rw [←norm_eq_fast_of_small b (leaf+n) hb z small,norm_partition b leaf n hb z small,eq,hash]
end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
