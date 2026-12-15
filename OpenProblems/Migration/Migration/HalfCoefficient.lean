import Migration.HalfTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {r h J : ℝ}

/-- A shared majorant of the lower-order terms. -/
def Dominated (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, |g x| ≤ 10*r^2*|iteratedDeriv 2 f x| + 41*r^3*|iteratedDeriv 1 f x| +
    132*r^4*|f x|

theorem weighted_slope {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (hp : 0 < h) (jp : 0 ≤ J)
    (small : ∀ x, |f x| * h ≤ 9/8*J)
    (large : ∀ x, |iteratedDeriv 2 f x| * h^5 ≤ 8/5*J)
    (x : ℝ) : |iteratedDeriv 1 f x| * h^3 ≤ 2*J := by
  let u := fun t => x+t
  have d (n : ℕ) (y : ℝ) :
      HasDerivAt (fun t => iteratedDeriv n f (u t)) (iteratedDeriv (n+1) f (u y)) y :=
    ((diff_jet sf n (u y)).comp y ((hasDerivAt_id' y).const_add x)).congr_deriv (mul_one _)
  have sm (y : ℝ) : |iteratedDeriv 0 f (u y)| ≤ 9/8*J/h := by
    rw [iteratedDeriv_zero]
    exact (le_div_iff₀ hp).mpr (small _)
  have lg (y : ℝ) : |iteratedDeriv 2 f (u y)| ≤ 8/5*J/h^5 :=
    (le_div_iff₀ (pow_pos hp 5)).mpr (large _)
  have low := Square.centered_upper (pow_pos hp 2) (fun y => (d 0 y).neg)
    (fun y => (d 1 y).neg) (fun y => by rw [Pi.neg_apply,abs_neg]; exact sm y)
    (fun y => by rw [abs_neg]; exact lg y)
  have high := Square.centered_upper (pow_pos hp 2) (d 0) (d 1) sm lg
  simp only [u,add_zero] at low high
  have e : |iteratedDeriv 1 f x| ≤ 9/8*J/h/h^2 + (8/5*J/h^5)*h^2/2 :=
    abs_le.mpr ⟨by linarith only [low],high⟩
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ h^3)).trans
  field_simp
  linarith

theorem Dominated.cost {f g : ℝ → ℝ} (d : Dominated r f g) (sf : ContDiff ℝ ∞ f)
    (rp : 0 < r) (hp : 0 < h) (jp : 0 ≤ J) (rate : r * h^2 ≤ 1/9)
    (small : ∀ x, |f x| * h ≤ 9/8*J)
    (large : ∀ x, |iteratedDeriv 2 f x| * h^5 ≤ 8/5*J)
    (x : ℝ) : |g x| ≤ 27*r^2*J/h^5 := by
  have md := weighted_slope sf hp jp small large x
  apply (le_div_iff₀ (pow_pos hp 5)).mpr
  apply (mul_le_mul_of_nonneg_right (d x) (pow_pos hp 5).le).trans
  calc
    _ = r^2 * (10*(|iteratedDeriv 2 f x| * h^5) +
        41*(r*h^2)*(|iteratedDeriv 1 f x| * h^3) + 132*(r*h^2)^2*(|f x| * h)) := by ring
    _ ≤ r^2 * (10*(8/5*J) + 41*(1/9)*(2*J) + 132*(1/9)^2*(9/8*J)) := by
      have t := large x
      have u := small x
      gcongr
    _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg r) jp]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.weighted_slope
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Dominated.cost
