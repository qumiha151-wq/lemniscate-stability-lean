import Migration.SlopeFare

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Accumulate only between the observation and the launch. -/
def ledger (P : ℕ → Panel) (k : ℕ → ℝ) (i j : ℕ) :=
  (∑ l ∈ Finset.range (j+1), fare P k i l) - ∑ l ∈ Finset.range i, fare P k i l

def Affordable (P : ℕ → Panel) (k : ℕ → ℝ) : Prop :=
  ∀ i ≤ 453, (k i)^2 * ledger P k i 453 ≤ 1/10^6

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem ledger_first : ledger P k i i = fare P k i i := by
  rw [ledger,Finset.sum_range_succ,add_sub_cancel_left]

theorem ledger_next : ledger P k i (j+1) = ledger P k i j + fare P k i (j+1) := by
  unfold ledger
  rw [Finset.sum_range_succ (n:=j+1)]
  ring

theorem Affordable.prefix (ok : Affordable P k) (hi : i ≤ j) (hj : j ≤ 453) :
    (k i)^2 * ledger P k i j ≤ 1/10^6 := by
  apply le_trans _ (ok i (hi.trans hj))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold ledger
  apply sub_le_sub _ le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun _ _ _ => fare_nonneg)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.ledger_first
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.ledger_next
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Affordable.prefix
