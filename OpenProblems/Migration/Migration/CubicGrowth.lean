import Migration.SlopeFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A rational bound for one growth step. The derivative inequality
reduces to the tangent line bound for exp at zero. -/
theorem exp_rational {x : ℝ} (hx : 0 ≤ x) :
    (2-x)*Real.exp x ≤ 2+x := by
  let F := fun t => (2+t) - (2-t)*Real.exp t
  have der (t : ℝ) : HasDerivAt F (1 - (1-t)*Real.exp t) t := by
    have d := hasDerivAt_id' t
    apply ((d.const_add 2).sub ((d.const_sub 2).mul (Real.hasDerivAt_exp t))).congr_deriv
    ring
  have mono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun t => (der t).differentiableAt)
    intro t
    rw [(der t).deriv]
    have k := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at k
    linarith only [k]
  have a := mono hx
  simpa only [F,add_zero,sub_zero,Real.exp_zero,mul_one,sub_self,sub_nonneg] using a

/-- Only rational inequalities need to be checked to accumulate the charges.
The majorant at a row includes its own contribution. -/
theorem budget_step {x p e q w : ℝ} (hx : 0 ≤ x) (cap : x ≤ 1/4)
    (pos : 0 ≤ p) (ep : 0 ≤ e) (le : e ≤ q) (test : (2+x)*(p+q) ≤ (2-x)*w) :
    Real.exp x*(p+e) ≤ w := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-x)
  rw [← mul_assoc]
  exact (mul_le_mul (exp_rational hx) (add_le_add le_rfl le) (add_nonneg pos ep)
    (by positivity)).trans test

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.exp_rational
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.budget_step
