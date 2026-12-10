import Migration.FourierFastNorm
import Migration.FourierPackedDiagonalSource

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

theorem weight_using_masks (b d : ℕ) (z : ℤ×ℤ) (x : ℝ) (hb : 0<b)
    (slow : x=((norm b d z.1+norm b d z.2:ℕ):ℝ))
    (size : x<(offset b:ℝ)) :
    x=((fastNorm b d z.1+fastNorm b d z.2:ℕ):ℝ) := by
  have sum : norm b d z.1+norm b d z.2 < offset b := by
    rw [slow] at size
    exact_mod_cast size
  rw [slow,norm_eq_fast_of_small _ _ hb z.1 (by omega),norm_eq_fast_of_small _ _ hb z.2 (by omega)]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.weight_using_masks
