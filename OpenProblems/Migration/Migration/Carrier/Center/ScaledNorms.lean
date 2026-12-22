import Migration.Carrier.Center.MixedChange

/-! # Weighted bounds on smoothed data with or without a fast variable -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]

theorem smooth_norm (s : Scales N R η) (u : j ≤ k) (t : OrderSum wt 0 f) :
    OrderSum (weight N) j (smooth R k f) ∧ orderNorm (weight N) j (smooth R k f) ≤
      orderNorm wt 0 f := by
  have e (m) : weight N m ^ j * ‖smooth R k f m‖ ≤ wt m ^ 0 * ‖f m‖ := by
    rw [smooth,norm_smul,Complex.norm_real,Real.norm_of_nonneg (taper_pos ..).le,
      ← mul_assoc,pow_zero]
    exact mul_le_mul_of_nonneg_right (s.neutral u m) (norm_nonneg _)
  have z := t.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) e
  exact ⟨z,z.tsum_le_tsum e t⟩

theorem scaled_norm {d : ℕ} (s : Scales N R η) (u : d ≤ k) (t : Mixed wt 0 wt j x) :
    Mixed (weight N) d wt j (scale (taper R k) x) ∧
    mixedNorm (weight N) d wt j (scale (taper R k) x) ≤ mixedNorm wt 0 wt j x := by
  have a (m) := order_scale _ (taper_pos R k m).le (t.row m)
  have e (m) : weight N m ^ d * orderNorm wt j (scale (taper R k) x m) ≤
      wt m ^ 0 * orderNorm wt j (x m) := by
    rw [scale,(a m).2,← mul_assoc,pow_zero]
    exact mul_le_mul_of_nonneg_right (s.neutral u m) (norm_nn (fun i => (wt_pos i).le) _ _)
  have z := t.total.of_nonneg_of_le (fun _ =>
    mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nn (fun i => (wt_pos i).le) _ _)) e
  exact ⟨⟨fun m => (a m).1,z⟩,z.tsum_le_tsum e t.total⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.smooth_norm
#print axioms MigrationGeometry.Carrier.Center.scaled_norm
