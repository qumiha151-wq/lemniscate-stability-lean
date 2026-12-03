import Migration.CrossRawQuartic226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

theorem readNorm_join (b d l r : ℕ) (hl : l < 2^(b*2^d)) :
    readNorm b (d+1) (l + (r <<< (b*2^d))) =
      readNorm b d l + readNorm b d r := by
  simp only [readNorm, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
