import Migration.ClockworkFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- The ratio is chosen in terms of the mesh size; the Poisson integral
then cancels both powers of h. -/
theorem choose_weight {h A D P Q L : ℝ} (hh : 0 < h) (hs : h ≤ 1/25)
    (ha : h*A ≤ P + h/2*(P+Q)) (hd : D ≤ h*Q) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (cost : ∀ q : ℝ, 0 ≤ q → q < 1 → (1-q^2)*L^2 ≤ (1-q)^2*A + q*D) :
    L^2 ≤ 3/5*(P+(P+Q)/50) + 5/12*Q := by
  let t := 3/5*h
  have ht : 0 < t := by unfold t; positivity
  have small : t < 1 := by unfold t; linarith
  have ed : 0 < 1+t := by positivity
  let q := (1-t)/(1+t)
  have qa : 0 ≤ q := div_nonneg (sub_nonneg.mpr small.le) ed.le
  have qb : q < 1 := (div_lt_one ed).mpr (by linarith)
  have l := (cost q qa qb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd qa))
  have p1 : 1-q^2 = 4*t/(1+t)^2 := by unfold q; field_simp; ring
  have p2 : 1-q = 2*t/(1+t) := by unfold q; field_simp; ring
  rw [p1,p2] at l
  unfold q at l
  field_simp at l
  have y : L^2 ≤ t*A + 5/12*Q := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
    have et : 4*t*(5/12)=h := by unfold t; ring
    linarith only [l,mul_nonneg (sq_nonneg t) (mul_nonneg hh.le hq),
      congrArg (fun z : ℝ => z * Q) et]
  apply y.trans
  apply add_le_add_left
  unfold t
  linarith only [ha,mul_le_mul_of_nonneg_right hs (add_nonneg hp hq)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.choose_weight
