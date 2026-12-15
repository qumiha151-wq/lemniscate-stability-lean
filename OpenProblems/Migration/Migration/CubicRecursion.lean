import Migration.CubicGrowth

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

def magnitude (D : Panel) : ℝ := Real.sqrt (D.integralMass / period)

theorem ledger_nonneg (le : i ≤ j+1) : 0 ≤ ledger P k i j := by
  apply sub_nonneg.mpr
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    (fun _ _ _ => fare_nonneg)

/-- A single linear pass computes the complete weighted sums, with no
per-observation exponential table. -/
theorem ledger_recur (h : i ≤ j) :
    ledger P k i j = Real.exp (bill P k i) *
      ((P i).magnitude + ledger P k (i+1) j) := by
  induction j, h using Nat.le_induction with
  | base =>
    have z : ledger P k (i+1) i = 0 := sub_self _
    rw [ledger_first,z,add_zero,fare,expense_self,mul_comm]
    rfl
  | succ j _ ih =>
    have e : fare P k i (j+1) =
        Real.exp (bill P k i) * fare P k (i+1) (j+1) := by
      rw [fare,fare,expense_step,Real.exp_add]
      ring
    rw [ledger_next,ledger_next,e,ih]
    ring

/-- Scalar checks on the proposed majorants, independent of the flow. -/
structure Accumulation (P : ℕ → Panel) (k q w : ℕ → ℝ) : Prop where
  start : w 454 = 0
  local_ : ∀ i ≤ 453, (2+bill P k i)*(q i+w (i+1)) ≤ (2-bill P k i)*w i
  total : ∀ i ≤ 453, (k i)^2*w i ≤ 1/10^6

theorem Accumulation.pays {q w : ℕ → ℝ} (h : Accumulation P k q w) (cap : BillCap P k)
    (test : ∀ i ≤ 453, (P i).magnitude ≤ q i) : Affordable P k := by
  have step (i : ℕ) (hi : i ≤ 454) : ledger P k i 453 ≤ w i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [h.start,ledger]
      exact (sub_self _).le
    | of_succ i hi ih =>
      have hb : i ≤ 453 := by omega
      have bp : 0 ≤ bill P k i := by
        have size := (P i).size
        unfold bill
        positivity
      have le := mul_le_mul_of_nonneg_left (add_le_add (test i hb) (le_refl (w (i+1))))
        (show 0 ≤ 2+bill P k i by positivity)
      rw [ledger_recur hb]
      exact budget_step bp (cap i hb) (Real.sqrt_nonneg _) (ledger_nonneg hi) ih
        (le.trans (h.local_ i hb))
  intro i hi
  exact (mul_le_mul_of_nonneg_left (step i (by omega)) (sq_nonneg _)).trans (h.total i hi)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.ledger_nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.ledger_recur
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Accumulation.pays
