import Migration.FluxFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
set_option maxHeartbeats 900000

/-- The linear change in the first derivative disappears from the first
diagonal entry. Its only contribution is a negative square. -/
theorem shifted_m00 (v w u t j b dc : ℝ) :
    m00 v w (dc+(w-t)*t+(v-u)*j) (b+7/4*(v^2-u^2)) =
      m00 u t dc b - (w-t)^2/2 + (v-u)*j +
        (v^2-u^2)*(5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2)) := by
  unfold m00
  ring

theorem shifted_m01 (v w u t a b c db : ℝ) :
    m01 v w (db+7/2*(v*w-u*t)) (c+(v-u)*t) (b+7/4*(v^2-u^2)) a =
      m01 u t db c b a + ((v-u)*t-7/4*(v^2-u^2)*a) := by
  unfold m01
  ring

theorem shifted_m11 (v u a b da : ℝ) :
    m11 v da (b+7/4*(v^2-u^2)) a = m11 u da b a + (v^2-u^2) := by
  unfold m11
  ring

/-- Diagonal dominance survives the two corrections whenever the reference
margin covers the loss in each row. -/
theorem shifted_margin (v w u t j a b c da db dc m : ℝ)
    (ref0 : |m01 u t db c b a| + m ≤ m00 u t dc b)
    (ref1 : |m01 u t db c b a| + m ≤ m11 u da b a)
    (cost0 : |(v-u)*t-7/4*(v^2-u^2)*a| + (w-t)^2/2 - (v-u)*j -
      (v^2-u^2)*(5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2)) ≤ m)
    (cost1 : |(v-u)*t-7/4*(v^2-u^2)*a| - (v^2-u^2) ≤ m) :
    margin v w a (b+7/4*(v^2-u^2)) (c+(v-u)*t) da
      (db+7/2*(v*w-u*t)) (dc+(w-t)*t+(v-u)*j) := by
  rw [margin,shifted_m00,shifted_m01,shifted_m11]
  apply Positive.of_diag
  · exact (abs_add_le ..).trans (by linarith only [ref0,cost0])
  · exact (abs_add_le ..).trans (by linarith only [ref1,cost1])

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shifted_m00
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shifted_m01
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shifted_m11
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shifted_margin
