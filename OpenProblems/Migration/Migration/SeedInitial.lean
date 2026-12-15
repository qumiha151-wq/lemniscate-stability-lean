import Migration.SeedLaunch
import Migration.SeedUpper

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Flow ProjectedAngle
def anchor : ℂ := (heightZero roof:ℂ)*Complex.I
def curve27 := rawCurve phi (fun _ => 8) (fun _ => anchor)

theorem raw_initial :
    ContDiff ℝ ∞ (Function.uncurry curve27) ∧ (∀ a, curve27 a 0 = anchor) ∧
    (∀ a, Function.Periodic (curve27 a) period) ∧
    (∀ a x, HasDerivAt (curve27 a) (8*(direction (phi a x)-centreDir phi a)) x) := by
  simpa only [curve27,Complex.ofReal_ofNat] using
    (raw_properties phi_smooth (contDiff_const (c:=(8:ℝ))) (contDiff_const (c:=anchor))
      (fun a => (phi_reflected a).periodic)).2

private theorem section_smooth (F : ℝ → ℝ → ℂ)
    (sm : ContDiff ℝ ∞ (Function.uncurry F)) (a : ℝ) : ContDiff ℝ ∞ (F a) :=
  sm.comp ((contDiff_const (c:=a)).prodMk contDiff_id)

theorem start_smooth (a : ℝ) : ContDiff ℝ ∞ (curve27 a) :=
  section_smooth curve27 raw_initial.1 a

theorem start_periodic (a : ℝ) : Function.Periodic (curve27 a) period := raw_initial.2.2.1 a

namespace Root
variable {a : ℝ} (r : Root a)
include r

theorem velocity (x : ℝ) :
    HasDerivAt (curve27 a) (8*direction (phi a x)) x := by
  simpa only [r.mean_zero,sub_zero] using raw_initial.2.2.2 a x

theorem regular (x : ℝ) : speed (curve27 a) x = 8 := by
  rw [speed,(r.velocity x).deriv,norm_mul,unit_direction,mul_one]
  norm_num

theorem vertical_velocity (x : ℝ) :
    HasDerivAt (fun y => (curve27 a y).im) (-8*Real.cos (perturb wave a x)) x := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (r.velocity x)).congr_deriv
  change (8*direction (phi a x)).im = _
  rw [Complex.mul_im,vertical]
  norm_num

theorem above (u : ℝ) : 1/100 ≤ (curve27 a u).im := by
  obtain ⟨x,hx,e⟩ := (start_periodic a).exists_mem_Ico₀ period_pos u
  rw [e]
  apply certified_upper.height verified r.1 (y:=fun t => (curve27 a t).im)
    _ r.vertical_velocity (Ico_subset_Icc_self hx)
  rw [raw_initial.2.1,anchor]
  simp

end Root

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.raw_initial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.start_smooth
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.start_periodic
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.velocity
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.regular
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.vertical_velocity
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.above
