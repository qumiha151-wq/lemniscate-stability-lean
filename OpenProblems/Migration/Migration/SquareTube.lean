import Migration.SquareIdentity

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open NormalJacobi

theorem Positive.of_diag {q r t : ℝ} (h₀ : |r| ≤ q) (h₁ : |r| ≤ t) :
    Positive q r t := by
  have q₀ := (abs_nonneg r).trans h₀
  refine ⟨q₀, (abs_nonneg r).trans h₁, ?_⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul h₀ h₁ (abs_nonneg r) q₀

/-- Transfer a Riccati certificate to perturbed curvature and first
derivative, using the derivative of the unperturbed correction. -/
theorem from_tube {v w j V W a b c a₁ b₁ c₁ m : ℝ}
    (h₀ : m + |riccati01 b₁ c b a| ≤ riccati00 v w j c₁ b)
    (h₁ : m + |riccati01 b₁ c b a| ≤ riccati11 v a₁ b a)
    (tube₁ : (5/2)*(V^2-v^2) + |7*(V*W-v*w)|/2 ≤ m)
    (tube₀ : (W^2-w^2)/2 - (5/4)*(V^4-v^4) + |7*(V*W-v*w)|/2 ≤ m) :
    margin V W a b (c+7/2*v*w) a₁ b₁ (c₁+7/2*(w^2+v*j)) := by
  have off : |m01 V W b₁ (c+7/2*v*w) b a| ≤
      |riccati01 b₁ c b a| + |7*(V*W-v*w)|/2 := by
    rw [show m01 V W b₁ (c+7/2*v*w) b a = riccati01 b₁ c b a - 7*(V*W-v*w)/2 from by
      unfold m01 riccati01
      ring]
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Positive.of_diag
  · unfold m00
    unfold riccati00 at h₀
    linarith only [h₀,tube₀,off]
  · unfold m11
    unfold riccati11 at h₁
    linarith only [h₁,tube₁,off]

theorem corrected_deriv {c v w : ℝ → ℝ} {x l c₁ j : ℝ}
    (dc : HasDerivAt c (l*c₁) x) (dv : HasDerivAt v (l*w x) x)
    (dw : HasDerivAt w (l*j) x) :
    HasDerivAt (fun s => c s + 7/2*v s*w s) (l*(c₁+7/2*((w x)^2+v x*j))) x := by
  apply (dc.add ((dv.const_mul (7/2)).mul dw)).congr_deriv
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.from_tube
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.corrected_deriv

