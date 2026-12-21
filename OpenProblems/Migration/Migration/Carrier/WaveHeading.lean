import Migration.Carrier.WaveAdvance

/-! # A smooth periodic tangent angle with a half-circle range -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def heading (s : ℝ) := 2 * arctan (ty s / (1+tx s))

theorem tx_offset (s : ℝ) : 0 < 1 + tx s := add_pos_of_pos_of_nonneg one_pos (tx_nonneg s)

theorem half_slope (s : ℝ) : 1 + (ty s/(1+tx s))^2 = 2/(1+tx s) := by
  have h := tx_offset s
  field_simp
  linear_combination tangent_unit s

theorem heading_d (s : ℝ) : HasDerivAt heading (k s) s := by
  have h := tx_offset s
  apply (((ty_d s).div ((tx_d s).const_add 1) h.ne').arctan.const_mul 2).congr_deriv
  simp only [Pi.div_apply]
  rw [half_slope]
  field_simp
  linear_combination k s * tangent_unit s

theorem heading_cos (s : ℝ) : cos (heading s) = tx s := by
  rw [heading,cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity),half_slope]
  have h := tx_offset s
  field_simp
  ring

theorem heading_sin (s : ℝ) : sin (heading s) = ty s := by
  rw [heading,sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,← sq,
    sq_sqrt (by positivity),half_slope]
  have h := tx_offset s
  field_simp

theorem heading_period : Function.Periodic heading (2*π) := fun s => by
  rw [heading,heading,tx_period s,ty_period s]

@[simp] theorem heading_zero : heading 0 = -π/2 := by
  simp only [heading,ty,tx,p_zero,k_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,add_zero,div_one,neg_div,div_self stress_pos.ne',arctan_neg,arctan_one]
  ring

@[simp] theorem heading_pi : heading π = π/2 := by
  simp [heading,ty,tx,stress_pos.ne',arctan_one]
  ring

theorem heading_smooth : ContDiff ℝ ∞ heading := by
  rw [contDiff_infty_iff_deriv,show deriv heading = k from funext (fun s => (heading_d s).deriv)]
  exact ⟨fun s => (heading_d s).differentiableAt,k_smooth⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.heading_d
#print axioms MigrationGeometry.Carrier.heading_cos
#print axioms MigrationGeometry.Carrier.heading_sin
#print axioms MigrationGeometry.Carrier.heading_period
