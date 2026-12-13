import Migration.ScalarFinal

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece

private theorem affine_square {e : ℝ → ℝ} (cont : Continuous e) (S b c : ℝ) :
    (∫ s in (0:ℝ)..S, (b * e s + c)^2) =
      b^2 * (∫ s in (0:ℝ)..S, e s ^ 2) +
      2*b*c * (∫ s in (0:ℝ)..S, e s) + S*c^2 := by
  have f : Continuous (fun s => b^2 * (e s)^2) := (cont.pow 2).const_mul _
  have g : Continuous (fun s => 2*b*c * e s) := cont.const_mul _
  have eq (s : ℝ) : (b * e s + c)^2 = b^2 * (e s)^2 + 2*b*c * e s + c^2 := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((f.intervalIntegrable ..).add (g.intervalIntegrable ..))
      intervalIntegrable_const,
    intervalIntegral.integral_add (f.intervalIntegrable ..) (g.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- A signed integral and a shifted quadratic budget follow from the same
quadratic estimate. Only the constant shift needs to be nonnegative. -/
theorem rms_shift {e : ℝ → ℝ} {S A C : ℝ} (cont : Continuous e) (pos : 0 < S)
    (a : 0 < A) (c : 0 ≤ C)
    (rms : S * (∫ s in (0:ℝ)..S, e s ^ 2) ≤ A^2) :
    (∫ s in (0:ℝ)..S, e s) ≤ A ∧
      S * (∫ s in (0:ℝ)..S, (e s + C)^2) ≤ (A+S*C)^2 := by
  have q : 0 ≤ ∫ s in (0:ℝ)..S, (S * e s + -A)^2 :=
    intervalIntegral.integral_nonneg_of_forall pos.le (fun _ => sq_nonneg _)
  rw [affine_square cont S S (-A)] at q
  have h : (∫ s in (0:ℝ)..S, e s) ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*S*A by positivity)
    linarith only [q,mul_le_mul_of_nonneg_left rms pos.le]
  refine ⟨h,?_⟩
  have shift := affine_square cont S 1 C
  simp only [one_mul] at shift
  rw [shift]
  linarith only [rms,mul_le_mul_of_nonneg_left h (show 0 ≤ 2*S*C by positivity)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.rms_shift
