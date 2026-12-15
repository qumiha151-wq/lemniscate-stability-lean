import Migration.SeedMoments
import Migration.SeedTangent

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The indicated root need not be specified by a numerical oracle. -/
def Root (a : ℝ) : Prop := |a| ≤ 1/10^5 ∧ average (seedDir wave a) = 0

theorem root_exists : ∃ a, Root a :=
  verified.closure odd_wave mean_small mean_neg

def phi (a x : ℝ) := perturb wave a x - Real.pi/2

theorem phi_smooth : ContDiff ℝ ∞ (Function.uncurry phi) := by
  have w : ContDiff ℝ ∞ (fun p : ℝ × ℝ => wave p.2) := wave_smooth.comp contDiff_snd
  unfold phi Function.uncurry perturb
  fun_prop

theorem phi_reflected (a : ℝ) : Square.Reflected (phi a) := by
  refine ⟨-Real.pi,fun x => ?_⟩
  rw [phi,show period/2 = Real.pi by unfold period;ring,odd_wave.perturbation a x,phi]
  ring

theorem Root.mean_zero {a : ℝ} (r : Root a) : centreDir phi a = 0 := by
  have e : (∫ x in (0:ℝ)..period, seedDir wave a x)=0 := by
    have h := r.2
    rw [average,smul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero period_pos.ne')
  have t : (fun x => direction (phi a x)) =
      fun x => seedDir wave a x*direction (-(Real.pi/2)) := by
    funext x
    simp only [phi,direction,seedDir,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [centreDir,t,intervalIntegral.integral_mul_const,e,zero_mul,mul_zero]

theorem vertical (a x : ℝ) : (direction (phi a x)).im = -Real.cos (perturb wave a x) := by
  rw [direction,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add]
  simp [phi,Real.sin_sub]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.root_exists
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.phi_smooth
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.phi_reflected
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.mean_zero
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.vertical
