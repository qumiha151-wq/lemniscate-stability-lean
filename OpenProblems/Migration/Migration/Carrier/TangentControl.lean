import Migration.Carrier.CurvatureGap

/-! # Direct estimates of the length excess and the uniform tangent error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def tangent (s : ℝ) := Complex.exp ((A.θ s : ℂ) * Complex.I)

theorem tangent_error (s : ℝ) : ‖A.tangent s - 1‖^2 = 2*(1-cos (A.θ s)) := by
  rw [Complex.sq_norm,Complex.normSq_sub,tangent,← Complex.sq_norm,
    Complex.norm_exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp [-Complex.ofReal_cos]; ring

theorem length_excess (a : A.Horizontal) (h : A.span ≤ π) :
    A.len - A.advance ≤ (A.energy * A.len^2)/16 := by
  have b := mul_le_mul_of_nonneg_right A.sag A.len_pos.le
  have u := A.length_control a h
  linarith [mul_le_mul_of_nonneg_right A.span_square A.len_pos.le]

theorem angle_distance (s t : ℝ) : |A.θ s - A.θ t| ≤ A.span := by
  rw [A.span_eq,abs_le]
  constructor <;> linarith [(A.interval s).1,(A.interval s).2,(A.interval t).1,(A.interval t).2]

theorem chord (s t : ℝ) : 1 - A.span^2/2 ≤ cos (A.θ t - A.θ s) := by
  have j : |sin ((A.θ t-A.θ s)/2)| ≤ A.span/2 :=
    abs_sin_le_abs.trans (by rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
                             exact div_le_div_of_nonneg_right (A.angle_distance t s) two_pos.le)
  have d := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at d
  rw [show A.θ t-A.θ s = 2*((A.θ t-A.θ s)/2) by ring,cos_two_mul_eq_one_sub]
  linarith

theorem cosine_projection (a : A.Horizontal) (s : ℝ) :
    (1-A.span^2/2)*A.len ≤ cos (A.θ s)*A.advance := by
  have v := A.total_mono (f := fun _ => 1-A.span^2/2)
    (g := fun t => cos (A.θ t - A.θ s)) continuous_const
      (Real.continuous_cos.comp (A.ct.sub continuous_const)) (fun t _ => A.chord s t)
  have e : (fun t => cos (A.θ t - A.θ s)) =
      (fun t => cos (A.θ s)*cos (A.θ t) + sin (A.θ s)*sin (A.θ t)) := by
    funext r; rw [cos_sub]; ring
  rw [e,A.total_const,A.total_mix (f := fun t => cos (A.θ t)) (g := fun t => sin (A.θ t))
    (Real.continuous_cos.comp A.ct) (Real.continuous_sin.comp A.ct),
    show A.total (fun t => sin (A.θ t)) = 0 from a.zero,mul_zero,add_zero] at v
  exact v

theorem tangent_control (a : A.Horizontal) (s : ℝ) :
    A.advance * ‖A.tangent s - 1‖^2 ≤ A.energy * A.len^2/2 := by
  rw [A.tangent_error]
  linarith [A.cosine_projection a s,A.length_lower,
    mul_le_mul_of_nonneg_right A.span_square A.len_pos.le]

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.tangent_control
#print axioms MigrationGeometry.Carrier.Slice.length_excess
