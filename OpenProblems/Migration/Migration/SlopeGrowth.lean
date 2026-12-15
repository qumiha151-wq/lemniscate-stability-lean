import Migration.SlopeNear

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

def BillCap (P : ℕ → Panel) (k : ℕ → ℝ) : Prop := ∀ j ≤ 453, bill P k j ≤ 1/4

theorem Plan.expense_full (p : Plan P k) (d : Wide P k u) (cap : BillCap P k)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (short : (P j).t (P j).S - (P i).t s ≤ 16^4*span (k i)) :
    expense P k i j ≤ 1/4 + (k i)^4/1000*((P j).t (P j).S-(P i).t s) := by
  induction j, hi using Nat.le_induction with
  | base =>
    rw [expense_self]
    exact (cap i hj).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (p.ordered le_rfl hj hs))))
  | succ j ij ih =>
    have prev := ((P (j+1)).monotone (p.clocks _ hj)).monotoneOn
      (P _).start (P _).final_mem (P _).size.le
    rw [← (p.joins j (by omega)).time] at prev
    have a := ih (by omega) ((sub_le_sub prev (le_refl ((P i).t s))).trans short)
    have b := p.bill_small d (Nat.le_succ_of_le ij) hj hs short
    rw [← (p.joins j (by omega)).time] at b
    rw [expense_next]
    linarith only [a,b]

theorem Plan.expense_local (p : Plan P k) (d : Wide P k u) (cap : BillCap P k)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S)
    (short : (P j).t a - (P i).t s ≤ 16^4*span (k i)) :
    Real.exp (expense P k i j) ≤ 2 := by
  have kp := zero_lt_one.trans_le (d.scales.roots i (hi.trans hj)).1
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
  rcases hi.eq_or_lt with e|lt
  · subst j
    rw [expense_self]
    linarith only [cap i hj,Real.log_two_gt_d9]
  cases j with
  | zero => omega
  | succ n =>
    have prev := ((P (n+1)).monotone (p.clocks _ hj)).monotoneOn (P _).start ha ha.1
    rw [← (p.joins n (by omega)).time] at prev
    have t := (sub_le_sub prev (le_refl ((P i).t s))).trans short
    have b := p.expense_full d cap (show i ≤ n by omega) (by omega) hs t
    have a := mul_le_mul_of_nonneg_left t (show 0 ≤ (k i)^4/1000 by positivity)
    have same : (k i)^4/1000 * (16^4 * span (k i)) = 16^4/(1000*9^4) := by
      unfold span
      field_simp
    rw [same] at a
    rw [expense_next]
    linarith only [a,b,cap _ hj,Real.log_two_gt_d9]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.expense_full
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.expense_local
