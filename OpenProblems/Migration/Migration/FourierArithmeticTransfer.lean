import Migration.FourierRawArithmetic
import Migration.FourierRawFields

namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- The arithmetic-only input certificate is definitionally the exact
same fold, rounding rule, and pair of rational identities as the
real-field enclosure checker. -/
theorem pureFits_eq (s : Spec) (l : List Raw) (L : ℕ) (b : Bound) :
    pureFits s l L b.center b.error=fits s l L b := by rfl

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.pureFits_eq
