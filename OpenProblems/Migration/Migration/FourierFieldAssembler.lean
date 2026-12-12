import Migration.FourierBucketBlocks

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

theorem counts_join {s : Spec} {x y : List Raw} {u v : ℕ×ℕ}
    (hx : pureCounts s x=u) (hy : pureCounts s y=v) :
    pureCounts s (x++y)=addCounts u v :=
  (pureCounts_append s x y).trans (congrArg₂ addCounts hx hy)

theorem strip_join {b K : ℕ} {s : Spec} {x y : List Raw} {u v : ℤ×ℤ}
    (hx : bucketStrip b K s x=u) (hy : bucketStrip b K s y=v) :
    bucketStrip b K s (x++y)=add u v :=
  (bucketStrip_append b K s x y).trans (congrArg₂ add hx hy)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.strip_join
