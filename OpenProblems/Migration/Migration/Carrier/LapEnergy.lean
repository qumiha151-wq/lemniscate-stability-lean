import Migration.Carrier.LapLength

/-! # Bending energy counts traversals without their orientation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

theorem density_lap (r : c ≠ 0) (X : ℝ → ℂ) (x : ℝ) :
    density (data (lap c X) x) = |c| * density (data X (c*x)) := by
  have s : deriv (lap c X) = c • lap c (deriv X) := funext (deriv_lap _ _)
  rw [data,data,s,deriv_const_smul_field,Pi.smul_apply,deriv_lap]
  simp only [density,lap,cross_sign,norm_smul,Real.norm_eq_abs,mul_pow]
  rw [show c^2 = |c|^2 from (sq_abs _).symm]
  rw [← mul_div_assoc]
  rw [div_mul_eq_div_div]
  field_simp [(abs_pos.mpr r).ne']

theorem lap_energy (p : Function.Periodic X (2*π)) (d : ContDiff ℝ 2 X)
    (v : ∀ x, deriv X x ≠ 0) (r : m ≠ 0) :
    energy (lap m X) = |(m:ℝ)| * energy X := by
  let f := fun x => density (data X x)
  have h : Continuous (data X) :=
    (d.continuous_deriv (by decide)).prodMk (d.deriv'.continuous_deriv le_rfl)
  have y : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (density_cont (d := data X x) (v x)).comp h.continuousAt
  have j : Function.Periodic f (2*π) := by
    intro x
    simp only [f,data,derivative_periodic p x,derivative_periodic (derivative_periodic p) x]
  have u : (m:ℝ) ≠ 0 := by exact_mod_cast r
  unfold energy
  simp_rw [density_lap u]
  rw [intervalIntegral.integral_const_mul,lap_average j y r,mul_div_assoc]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.lap_energy
