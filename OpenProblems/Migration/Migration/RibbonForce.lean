import Migration.RibbonSlice

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def trialRate (f B P : ℝ → ℝ) (x : ℝ) :=
  -iteratedDeriv 4 f x + iteratedDeriv 1 f x*(P x - 5/4*deriv B x)

def sampled (f P : ℝ → ℝ) :=
  let c := turns (f 0 + Real.pi/2)
  normalRate f 0 * c.im -
    (P 0 - iteratedDeriv 1 f 0*iteratedDeriv 2 f 0) * c.re

namespace Slice
variable {f B P : ℝ → ℝ} {k m j d h : ℝ} (w : Slice f B P k m j d h)
include w

theorem estimate {x : ℝ} (hx : x ∈ Icc 0 period) :
    |phaseRate f x - trialRate f B P x| ≤ k*(16*tolerance k j h+5/4*d) := by
  have t : phaseRate f x - trialRate f B P x =
      iteratedDeriv 1 f x * ((ramp f x-P x) -
        5/4 * (2*iteratedDeriv 1 f x*iteratedDeriv 2 f x-deriv B x)) := by
    unfold phaseRate trialRate ramp
    ring
  rw [t,abs_mul]
  apply mul_le_mul (w.v x) _ (abs_nonneg _) w.kp.le
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/4)]
  exact add_le_add (w.primitive hx) (mul_le_mul_of_nonneg_left (w.slope x hx) (by norm_num))

theorem sample_error (a : |f 0 + Real.pi/2| ≤ 3) :
    |sampleRate f - sampled f P| ≤ 32*tolerance k j h := by
  let q := f 0 + Real.pi/2
  have c : |(turns q).re| ≤ 2 := by
    have u := (turns_bound a).1
    change |Real.cos q - (turns q).re| ≤ _ at u
    have t := abs_le.mp (Real.abs_cos_le_one q)
    exact abs_le.mpr ⟨by linarith only [t.1,(abs_le.mp u).2],
      by linarith only [t.2,(abs_le.mp u).1]⟩
  have v : sampleRate f - sampled f P = -((ramp f 0-P 0)*(turns q).re) := by
    unfold sampleRate sampled tangentRate ramp q
    ring
  rw [v,abs_neg,abs_mul]
  exact (mul_le_mul (w.primitive ⟨le_rfl,period_pos.le⟩) c (abs_nonneg _)
    (mul_nonneg (by norm_num) w.good)).trans_eq (by ring)

end Slice

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.estimate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.sample_error
