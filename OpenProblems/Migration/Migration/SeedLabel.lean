import Migration.SeedLaunch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel ProjectedAngle

theorem label_identity {f L : ℝ → ℝ} {m : ℝ} (h : Gauge f L 0 m) : L = id := by
  have e : m = 1 := by
    have b := h.ratio
    rw [norm_zero] at b
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  have d (x : ℝ) : HasDerivAt (fun t => L t - t) 0 x := by
    apply ((h.slope x).sub (hasDerivAt_id' x)).congr_deriv
    rw [e,sub_zero,unit_direction,div_one,sub_self]
  funext x
  have c := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) x 0
  exact sub_eq_zero.mp (c.trans (by rw [h.zero,sub_zero]))

theorem Root.label {a : ℝ} (r : Root a) {D : Panel} (ph : D.f D.S = phi a) :
    D.run.L D.S = id := by
  have z : centreDir D.f D.S = 0 := by
    rw [centreDir,ph]
    exact r.mean_zero
  have g := gauge D.final_mem (by rw [z,norm_zero];norm_num)
  rw [z] at g
  exact label_identity g

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.label_identity
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.label
