import Migration.DirectTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ}

theorem Light.fare_le (z : Light P k) (i j : ℕ) (hj : j ≤ 453) :
    fare P k i j ≤ 1/10^14 := by
  have a : 2*expense P k i j ≤ charge P k j := by
    have h : 0 ≤ ∑ l ∈ Finset.range i, bill P k l := by
      apply Finset.sum_nonneg
      intro l _
      have pos := (P l).size
      unfold bill
      positivity
    unfold expense charge
    linarith only [h]
  have b : Real.exp (expense P k i j) ^ 2 ≤ Real.exp (charge P k j) := by
    rw [sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [a]
  rcases le_total 0 (P j).integralMass with m|m
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [fare,mul_pow,Real.sq_sqrt (div_nonneg m period_pos.le)]
    have d := mul_le_mul (div_le_self m (show 1 ≤ period by
      unfold period; linarith only [Real.pi_gt_three])) b (sq_nonneg _) m
    exact d.trans ((z j hj).trans (by norm_num))
  · rw [fare,Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg m period_pos.le)]
    norm_num

theorem MirrorPath.affordable (h : MirrorPath P k) : Affordable P k := by
  intro i hi
  have c : ledger P k i 453 ≤ 454 * (1/10^14) := by
    unfold ledger
    refine (sub_le_self _ (Finset.sum_nonneg (fun _ _ => fare_nonneg))).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range 454, (1:ℝ)/10^14 := by
        apply Finset.sum_le_sum
        intro j hj
        exact h.light.fare_le i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; norm_num
  exact (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.positive i hi).le (h.roots i hi).2 2)
      (by norm_num : (0:ℝ) ≤ 454 * (1/10^14))).trans (by norm_num))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Light.fare_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.affordable
