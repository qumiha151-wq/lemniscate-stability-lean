import PenalizedMigration.BasinHomotopy

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

variable {γ y : ℝ → ℂ} {r ε : ℝ} {f : ℝ → ℝ}

/-- Work in the original labels and compare the two accumulated lengths
there. The bound does not use any derivative of the inverse map. -/
theorem arc_bound (c : Chart γ r f) (n : Within γ ε y)
    {x : ℝ} (hx : x ∈ Icc 0 period) :
    |distanceAlong y x-r*x| ≤ ε * period := by
  have v : Continuous (speed y) :=
    (contDiff_infty_iff_deriv.mp n.smooth).2.continuous.norm
  have u : Continuous (fun s => speed y s-r) := v.sub continuous_const
  have m := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun s => |speed y s-r|) (g:=fun _ => ε)
    hx.1 (u.abs.intervalIntegrable ..) intervalIntegrable_const
    (fun t _ => by rw [←c.speed_eq t]; exact (n.speed t).le)
  have b := (intervalIntegral.abs_integral_le_integral_abs hx.1).trans m
  rw [intervalIntegral.integral_sub (v.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,smul_eq_mul,mul_comm x r] at b
  have ne := (dist_nonneg.trans_lt (n.velocity 0)).le
  exact b.trans (by rw [mul_comm x ε]; exact mul_le_mul_of_nonneg_left hx.2 ne)

theorem scale_bound (c : Chart γ r f) (n : Within γ ε y) :
    |scaleOf y-r| ≤ ε := by
  have b := arc_bound c n (right_mem_Icc.mpr period_pos.le)
  rw [scaleOf,div_sub' period_pos.ne',mul_comm period r,abs_div,abs_of_pos period_pos]
  exact (div_le_iff₀ period_pos).mpr b

theorem label_mem (p : Loop y) {x : ℝ} (hx : x ∈ Icc 0 period) :
    label y x ∈ Icc 0 period := by
  have inc := (strictMono_of_deriv_pos p.label_positive).monotone
  have k : label y period = period := by
    simpa only [zero_add,p.label_zero] using p.label_shift 0
  exact ⟨p.label_zero.symm.le.trans (inc hx.1),(inc hx.2).trans k.le⟩

theorem label_scaled (p : Loop y) (x : ℝ) :
    distanceAlong y (label y x) / scaleOf y = x := by
  rw [p.label_distance,mul_div_cancel_left₀ _ p.scale_pos.ne']

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.arc_bound
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.scale_bound
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.label_mem
