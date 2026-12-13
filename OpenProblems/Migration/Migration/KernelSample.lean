import Migration.ClockworkFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
set_option backward.isDefEq.respectTransparency false

variable {f g : ℝ → ℝ}

/-- The midpoint weight has absolute value at most half the cell width.
Its derivative contributes exactly the integral of the square. -/
theorem sample_square_interval (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    {a b : ℝ} (hab : a < b) :
    (b-a)/2 * ((f a)^2 + (f b)^2) ≤
      ∫ x in a..b, (f x)^2 + (b-a)/2 * ((f x)^2 + (g x)^2) := by
  let F := fun x => (x - (a+b)/2) * (f x)^2
  let D := fun x => (f x)^2 + (x - (a+b)/2) * (2*f x*g x)
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)
  have cD : Continuous D := by unfold D; fun_prop
  have dF (x : ℝ) : HasDerivAt F (D x) x := by
    apply (((hasDerivAt_id' x).sub_const ((a+b)/2)).mul ((df x).pow 2)).congr_deriv
    simp only [D, Pi.pow_apply]
    ring
  calc
    _ = F b - F a := by unfold F; ring
    _ = ∫ x in a..b, D x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x)
        (cD.intervalIntegrable ..)).symm
    _ ≤ _ := by
      have ct : Continuous (fun x => (f x)^2 + (b-a)/2 * ((f x)^2 + (g x)^2)) := by
        fun_prop
      apply intervalIntegral.integral_mono_on hab.le (cD.intervalIntegrable ..)
        (ct.intervalIntegrable ..)
      intro x hx
      unfold D
      linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sq_nonneg (f x - g x)),
        mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (f x + g x))]

theorem sample_diff_interval (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    {a b : ℝ} (hab : a < b) :
    (f b-f a)^2 ≤ (b-a) * ∫ x in a..b, (g x)^2 := by
  let d := f b - f a
  let L := b-a
  have h : 0 ≤ ∫ x in a..b, L^2*(g x)^2 - (2*L*d)*g x + d^2 := by
    apply intervalIntegral.integral_nonneg_of_forall hab.le
    intro x
    linarith only [sq_nonneg (L*g x-d)]
  have c₁ : Continuous (fun x => L^2*(g x)^2) := continuous_const.mul (cg.pow 2)
  have c₂ : Continuous (fun x => (2*L*d)*g x) := continuous_const.mul cg
  have cs : Continuous (fun x => L^2*(g x)^2 - (2*L*d)*g x) := c₁.sub c₂
  rw [intervalIntegral.integral_add (cs.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_sub (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x)
      (cg.intervalIntegrable ..)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  dsimp only [d,L] at h
  linarith only [h]

theorem sample_square (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    {h : ℝ} (hh : 0 < h) (n : ℤ) :
    h/2 * ((f (h*n))^2 + (f (h*((n:ℝ)+1)))^2) ≤
      ∫ x in h*(n:ℝ)..h*((n:ℝ)+1), (f x)^2 + h/2 * ((f x)^2 + (g x)^2) := by
  have e : h*((n:ℝ)+1) - h*n = h := by ring
  have q := sample_square_interval df cg (sub_pos.mp (hh.trans_eq e.symm :
    0 < h*((n:ℝ)+1) - h*n))
  rwa [e] at q

theorem sample_diff (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (f (h*((n:ℝ)+1)) - f (h*n))^2 ≤
      h * ∫ x in h*(n:ℝ)..h*((n:ℝ)+1), (g x)^2 := by
  have e : h*((n:ℝ)+1) - h*n = h := by ring
  have q := sample_diff_interval df cg (sub_pos.mp (hh.trans_eq e.symm :
    0 < h*((n:ℝ)+1) - h*n))
  rwa [e] at q

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.sample_square_interval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.sample_diff_interval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.sample_square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.sample_diff
