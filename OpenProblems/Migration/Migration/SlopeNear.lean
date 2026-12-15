import Migration.SlopePart

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem Plan.clock_lower (p : Plan P k) (hj : j ≤ 453) :
    3000*(P j).S ≤ (P j).t (P j).S - (P j).t 0 := by
  let D := P j
  let F := fun v => D.t v-3000*v
  have der (v : ℝ) (hv : v ∈ Ioo 0 D.S) : HasDerivAt F (D.ρ v^4-3000) v := by
    exact ((p.clocks j hj v hv).sub ((hasDerivAt_id' v).const_mul 3000)).congr_deriv
      (by rw [mul_one])
  have mono : MonotoneOn F (Icc 0 D.S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact (D.st.continuous.sub (continuous_const.mul continuous_id')).continuousOn
    · rw [interior_Icc]
      exact fun v hv => (der v hv).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro v hv
      rw [(der v hv).deriv]
      exact sub_nonneg.mpr ((by norm_num : (3000:ℝ) ≤ (15/2)^4).trans
        (pow_le_pow_left₀ (by norm_num) (p.base j hj v (Ioo_subset_Icc_self hv)) _))
  have y := mono D.start D.final_mem D.size.le
  dsimp only [F,D] at y
  linarith only [y]

theorem Plan.bill_small (p : Plan P k) (d : Wide P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (short : (P j).t (P j).S - (P i).t s ≤ 16^4*span (k i)) :
    bill P k j ≤ (k i)^4/1000*((P j).t (P j).S-(P j).t 0) := by
  have r := (d.adjacent i (hi.trans hj) s hs j hj _ (P j).final_mem
    (p.ordered hi hj hs) short).ratio
  have kp := zero_lt_one.trans_le (d.scales.roots j hj).1
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kp.le r 4) (P j).size.le
  have t := mul_le_mul_of_nonneg_left (p.clock_lower hj) (pow_nonneg
    (zero_lt_one.trans_le (d.scales.roots i (hi.trans hj)).1).le 4)
  unfold bill
  linarith only [q,t,mul_pos (P j).size (pow_pos kp 4)]

theorem expense_next : expense P k i (j+1) = expense P k i j + bill P k (j+1) := by
  unfold expense
  rw [Finset.sum_range_succ (n:=j+1)]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.clock_lower
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.bill_small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.expense_next
