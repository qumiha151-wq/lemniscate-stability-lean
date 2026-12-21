import Migration.Carrier.CubicLower

/-! # An explicit coercivity constant for every cell narrower than a half turn -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

theorem length_gap (h : A.span < π) :
    512 * A.margin^2 * A.energy ≤ A.len^4 * A.loss := by
  have p := A.margin_pos h
  have k := A.loss_nn
  rcases A.energy_nn.eq_or_lt with e|e
  · rw [← e,mul_zero]; positivity
  have d := A.cube_lower.trans (mul_le_mul_of_nonneg_left (A.cube_upper h) A.len_pos.le)
  field_simp at d
  linarith

theorem gap (a : A.Horizontal) (h : A.span < π) :
    512 * A.margin^6 * A.energy ≤ A.advance^4 * A.loss := by
  have p := A.margin_pos h
  have q := A.length_control a h.le
  have d := pow_le_pow_left₀ (mul_nonneg p.le A.len_pos.le) q 4
  rw [mul_pow] at d
  have t := mul_le_mul_of_nonneg_right d A.loss_nn
  linarith [mul_le_mul_of_nonneg_left (A.length_gap h) (by positivity : 0 ≤ A.margin^4)]

theorem norm_gap (a : A.Horizontal) (h : A.span < π) :
    16 * √2 * A.margin^3 / A.advance^2 * √A.energy ≤ √A.loss := by
  have p := a.pos
  have r := A.margin_pos h
  have b := A.energy_nn
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt A.loss_nn,mul_pow,Real.sq_sqrt b,div_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  linarith [A.gap a h]

theorem fixed_gap {D : ℝ} (a : A.Horizontal) (j : A.span ≤ D) (d : D < π) :
    (512 * cos (D/2)^6 / A.advance^4) * A.energy ≤ A.loss := by
  have n := A.span_nn.trans j
  have c : 0 < cos (D/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have m : cos (D/2) ≤ A.margin :=
    cos_le_cos_of_nonneg_of_le_pi (div_nonneg A.span_nn two_pos.le) (by linarith [pi_pos])
      (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos a.pos _),mul_comm A.loss]
  apply le_trans _ (A.gap a (j.trans_lt d))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.le m _) (by norm_num)) A.energy_nn

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.gap
#print axioms MigrationGeometry.Carrier.Slice.norm_gap
#print axioms MigrationGeometry.Carrier.Slice.fixed_gap
