import Migration.DirectIdentity

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem parabola {f g b : ℝ → ℝ} {B : ℝ}
    (d : ∀ s, HasDerivAt f (g s) s) (e : ∀ s, HasDerivAt g (b s) s)
    (lo : ∀ s, -B ≤ b s) : f 0+g 0-B/2 ≤ f 1 := by
  let G := fun s => g s + B*s
  have dg (s : ℝ) : HasDerivAt G (b s+B) s :=
    ((e s).add ((hasDerivAt_id' s).const_mul B)).congr_deriv (by ring)
  have a := monotone_of_deriv_nonneg (fun s => (dg s).differentiableAt)
    (fun s => by rw [(dg s).deriv]; linarith only [lo s])
  let F := fun s => f s + B/2*s^2 - g 0*s
  have df (s : ℝ) : HasDerivAt F (G s-G 0) s := by
    apply (((d s).add (((hasDerivAt_id' s).pow 2).const_mul (B/2))).sub
      ((hasDerivAt_id' s).const_mul (g 0))).congr_deriv
    dsimp only [G]
    ring
  have m : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s _ => (df s).continuousAt.continuousWithinAt)
      (fun s _ => (df s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(df s).deriv]
    exact sub_nonneg.mpr (a (interior_subset hs))
  have z := m (show (0:ℝ) ∈ Ici 0 by norm_num) (show (1:ℝ) ∈ Ici 0 by norm_num) zero_le_one
  dsimp only [F] at z
  linarith only [z]

/-- Taylor's inequality in the direction of the derivative, with step
equal to slope divided by the second derivative bound. -/
theorem landau_upper {k J U : ℝ} (kp : 0 < k) (jp : 0 < J)
    {u t j : ℝ → ℝ} (d : ∀ x, HasDerivAt u (k*t x) x)
    (e : ∀ x, HasDerivAt t (k*j x) x) (hi : ∀ x, u x ≤ U) (lo : ∀ x, -J ≤ j x) (x : ℝ) :
    t x ^ 2 ≤ 2*J*(U-u x) := by
  let a := fun s => x + (t x/(k*J))*s
  have da (s : ℝ) : HasDerivAt a (t x/(k*J)) s :=
    (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)
  have d1 (s : ℝ) : HasDerivAt (u ∘ a) (t (a s)*(t x/J)) s := by
    apply ((d _).comp s (da s)).congr_deriv
    field_simp
  have d2 (s : ℝ) : HasDerivAt (fun y => t (a y)*(t x/J)) (j (a s)*(t x/J)^2) s := by
    apply (((e _).comp s (da s)).mul_const (t x/J)).congr_deriv
    field_simp
  have b (s : ℝ) : -(t x^2/J) ≤ j (a s)*(t x/J)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lo (a s)) (sq_nonneg (t x/J)))
    exact le_of_eq (by field_simp)
  have q := (parabola d1 d2 b).trans (hi (a 1))
  rw [Function.comp_apply,show a 0=x by simp [a]] at q
  field_simp at q
  linarith only [q]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.landau_upper
