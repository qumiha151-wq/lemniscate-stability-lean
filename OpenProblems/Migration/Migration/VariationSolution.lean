import Migration.VariationLinear
import Migration.VariationStep
import Migration.VariationOperators
import Migration.VariationInverse
import Migration.VariationShift

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


namespace LaunchStep
variable {D : ℝ} (S : LaunchStep D)

def correction (x : Spectrum S.h) := lift S.pos (angleRhs x)

theorem solve_eq {d : Data} (b : ‖d‖<D+1) : S.solve d-S.correction (S.solve d)=heat S.h d := by
  have eq := (S.solve_spec b).2
  change heat S.h d+S.correction (S.solve d)=_ at eq
  exact sub_eq_iff_eq_add.mpr eq.symm

/-- The inverse function theorem is applied in the path space. The
linearized fixed point operator is a strict contraction at the solution. -/
theorem solve_smooth {d : Data} (b : ‖d‖<D+1) :
    ContDiffAt ℝ ∞ S.solve d := by
  have sm : ContDiff ℝ ∞ S.correction := (lift_smooth S.pos).comp (rhs_smooth S.h)
  have ball : ∀ᶠ z in 𝓝 (S.solve d), ‖z‖<D+2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (S.solve_strict b))
  obtain ⟨L,hl,inv⟩ := smooth_local_inverse (x:=S.solve d) sm S.small (by
    filter_upwards [ball] with z hz
    have hh := S.pos
    rw [mul_assoc]
    exact (lift_change ..).trans (mul_le_mul_of_nonneg_left
      ((rhs_bounds S.ball).2 z _ hz.le (S.solve_spec b).1) (by positivity)))
  rw [S.solve_eq b] at hl
  apply (hl.comp d (heat_smooth S.h).contDiffAt).congr_of_eventuallyEq
  have room : ∀ᶠ a : Data in 𝓝 d, ‖a‖<D+1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds b)
  filter_upwards [room,(S.solve_cont b).eventually inv] with a ha hv
  change L (S.solve a-S.correction (S.solve a)) = S.solve a at hv
  rw [S.solve_eq ha] at hv
  exact hv.symm

/-- Translation is implemented by shifting the data alone, so no
differentiability of spatial translation on the whole Banach ball is needed. -/
theorem solve_shift {d : Data} (b : ‖d‖<D+1) (a : ℝ) :
    S.solve (shiftData a d)=shiftSpectrum a (S.solve d) := by
  have h : ‖shiftData a d‖<D+1 := (shiftData_norm a d).trans_lt b
  symm
  apply S.solve_unique h ((shiftSpectrum_norm a _).trans_le (S.solve_spec b).1)
  rw [←shift_picard,(S.solve_spec b).2]

end LaunchStep

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.LaunchStep.solve_smooth
#print axioms MigrationGeometry.RestartDuhamel.LaunchStep.solve_shift
