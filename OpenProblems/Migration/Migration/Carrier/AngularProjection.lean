import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Migration.Carrier.AngularRange

/-! # Translational displacement controls length on the narrow side -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def margin := cos (A.span/2)

theorem margin_pos (h : A.span < π) : 0 < A.margin :=
  cos_pos_of_mem_Ioo ⟨by linarith [A.span_nn,pi_pos],by linarith⟩

theorem cos_lower (h : A.span ≤ π) (s : ℝ) : A.margin ≤ cos (A.shifted s) := by
  rw [← cos_abs]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (A.centered s)

theorem cos_ge (h : A.span ≤ π) (s : ℝ) : 0 ≤ cos (A.shifted s) :=
  cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp (A.centered s)).1],
    by linarith [(abs_le.mp (A.centered s)).2]⟩

theorem projection :
    A.total (fun s => cos (A.shifted s)) =
      cos A.mid * A.advance + sin A.mid * A.offset := by
  unfold advance offset
  rw [← A.total_mix (f := fun s => cos (A.θ s)) (g := fun s => sin (A.θ s))
    (Real.continuous_cos.comp A.ct) (Real.continuous_sin.comp A.ct)]
  congr 1
  funext s
  rw [shifted,cos_sub]
  ring

structure Horizontal (A : Slice) : Prop where
  pos : 0 < A.advance
  zero : A.offset = 0

theorem projected_upper (q : A.Horizontal) :
    A.total (fun s => cos (A.shifted s)) ≤ A.advance := by
  rw [A.projection,q.zero,mul_zero,add_zero]
  exact mul_le_of_le_one_left q.pos.le (cos_le_one _)

theorem length_lower : A.advance ≤ A.len := by
  unfold advance len
  exact A.total_mono (Real.continuous_cos.comp A.ct) continuous_const fun s _ => cos_le_one _

theorem length_control (q : A.Horizontal) (h : A.span ≤ π) :
    A.margin * A.len ≤ A.advance := by
  rw [← A.total_const]
  exact (A.total_mono continuous_const (Real.continuous_cos.comp A.shifted_cont)
    (fun s _ => A.cos_lower h s)).trans (A.projected_upper q)

theorem length_upper (q : A.Horizontal) (h : A.span < π) :
    A.len ≤ A.advance / A.margin := by
  rw [le_div_iff₀ (A.margin_pos h),mul_comm]
  exact A.length_control q h.le

theorem sag : 1 - A.margin ≤ A.span^2/8 := by
  unfold margin
  rw [show A.span/2 = 2*(A.span/4) by ring,cos_two_mul_eq_one_sub]
  have t := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := A.span/4)) 2
  rw [sq_abs,sq_abs] at t
  linarith

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.projection
#print axioms MigrationGeometry.Carrier.Slice.length_upper
#print axioms MigrationGeometry.Carrier.Slice.sag
