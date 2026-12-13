import Migration.KernelMesh
import Migration.KernelChoice
import Migration.KernelWeight
import Migration.KernelDifference

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open Laurent

def meanNorm (F : ℝ → ℂ) := period⁻¹ * ∫ x in (0:ℝ)..period, ‖F x‖

/-- This multiplier estimate works for any differentiable real symbol
with square integrable value and derivative. -/
theorem multiplier {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (ifn : Integrable (fun x => (f x)^2)) (ign : Integrable (fun x => (g x)^2))
    {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/25)
    {F : ℝ → ℂ} (c : Continuous F) (e : ∀ n, coeff F n = (f (h*n) : ℂ)) :
    let P := ∫ x, (f x)^2
    let Q := ∫ x, (g x)^2
    meanNorm F ^ 2 ≤ 3/5*(P+(P+Q)/50)+5/12*Q ∧
    h * circleEnergy F ≤ P+(P+Q)/50 := by
  let a : ℤ → ℝ := fun n => f (h*n)
  have eq : ∀ n, coeff F n = (a n:ℂ) := e
  obtain ⟨ha,D,ds,hd⟩ := mesh_bounds df cg ifn ign hh (sample_sum c eq)
  have diff : HasSum (fun n => (a (n+1)-a n)^2) D := by
    simpa only [a,Int.cast_add,Int.cast_one] using ds
  have hp : 0 ≤ ∫ x, (f x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hq : 0 ≤ ∫ x, (g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  dsimp only
  constructor
  · apply choose_weight hh hs ha hd hp hq
    intro q lo hi
    rw [← damp_energy c eq diff q]
    exact poisson_cost c lo hi
  · linarith only [ha,mul_le_mul_of_nonneg_right hs (add_nonneg hp hq)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.multiplier
