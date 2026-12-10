import Migration.FourierTimeBuckets
import Migration.FourierPackedCounts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

theorem bucketStrip_append (b K : ℕ) (s : Spec) (x y : List Raw) :
    bucketStrip b K s (x++y)=add (bucketStrip b K s x) (bucketStrip b K s y) := by
  induction x with
  | nil => simp [bucketStrip,add]
  | cons a l ih =>
    change add (stripTerm b K s a) (bucketStrip b K s (l++y))=add
      (add (stripTerm b K s a) (bucketStrip b K s l)) (bucketStrip b K s y)
    rw [ih]
    simp [add,Int.add_assoc]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.bucketStrip_append
