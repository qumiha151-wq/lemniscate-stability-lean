import Migration.FineMean

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery.Parametric

theorem mean_close : ‖average (seedDir wave alpha)‖ ≤ 1/2^212 + 1/2^224 := by
  have t := avg_near (cdir wave_smooth.continuous alpha) proxy_cont
    (L:=1/2^212) (fun x _ => close_proxy x)
  exact (norm_le_norm_sub_add (average (seedDir wave alpha)) (average proxy)).trans
    (add_le_add t mean_bound)

/-- The actual IVT root lies within this rational interval. No
hypothesis on the rounding of the numerical solver is needed. -/
theorem enclosure {a : ℝ} (h : Root a) : |a-alpha| ≤ 1/2^210 := by
  have b : |alpha| ≤ 1/10^5 := alpha_small.trans (by norm_num)
  exact (inverse verified mean_neg h b).trans
    ((mul_le_mul_of_nonneg_left mean_close (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num))

def fundamental : ℤ :=
  116551335380181280964503413462623845289257279165849890179591887910215679029562

theorem fundamental_eq : -2110903/(2:ℝ)^20 - alpha = -(fundamental:ℝ)/2^255 := by
  norm_num [alpha,numer,fundamental]

theorem exact_angle {a x : ℝ} :
    phi a x = phi alpha x - (a-alpha)*Real.sin x := by
  unfold phi perturb
  ring

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.mean_close
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.enclosure
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.fundamental_eq
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.exact_angle
