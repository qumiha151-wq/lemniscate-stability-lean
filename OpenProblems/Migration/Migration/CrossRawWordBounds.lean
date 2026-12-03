import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

/-- Widths compose when two consecutive digit blocks are joined. -/
theorem radix_blocks_fit (b d l r : ℕ)
    (hl : l < (1:ℕ) <<< (b*2^d)) (hr : r < (1:ℕ) <<< (b*2^d)) :
    l + (r <<< (b*2^d)) < (1:ℕ) <<< (b*2^(d+1)) := by
  have hw : b*2^(d+1) = b*2^d + b*2^d := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at *
  rw [hw,pow_add]
  calc
    l + r * 2^(b*2^d) < 2^(b*2^d) + r * 2^(b*2^d) := Nat.add_lt_add_right hl _
    _ = (r+1)*2^(b*2^d) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2^(b*2^d)*2^(b*2^d) := Nat.mul_le_mul_right _ hr

theorem radix_norm_join (b d l r : ℕ) (hl : l < (1:ℕ) <<< (b*2^d)) :
    readNorm b (d+1) (l + (r <<< (b*2^d))) = readNorm b d l + readNorm b d r :=
  norm_block_join _ _ _ _ (by simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hl)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
