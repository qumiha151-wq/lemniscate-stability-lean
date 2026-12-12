import Migration.FourierDigitPartition

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
theorem exact_weight_total (b d : ℕ) (z : ℤ×ℤ) (P : ℝ) (r i total : ℕ) (hb : 0<b)
    (eq : P=((norm b d z.1+norm b d z.2:ℕ):ℝ)) (small : P<offset b)
    (hr : norm b d z.1<offset b→fastNorm b d z.1=r)
    (hi : norm b d z.2<offset b→fastNorm b d z.2=i) (sum : r+i=total) :
    P=(total:ℝ) := by
  rw [eq] at small ⊢
  have s : norm b d z.1+norm b d z.2<offset b := by exact_mod_cast small
  have sr : norm b d z.1<offset b := by omega
  have si : norm b d z.2<offset b := by omega
  have val : norm b d z.1+norm b d z.2=total :=
    (congrArg₂ Nat.add ((norm_eq_fast_of_small b d hb z.1 sr).trans (hr sr))
      ((norm_eq_fast_of_small b d hb z.2 si).trans (hi si))).trans sum
  exact_mod_cast val
end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
