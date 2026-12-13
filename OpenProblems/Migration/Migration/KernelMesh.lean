import Migration.KernelGrid
import Migration.KernelSample

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false


/-- A trapezoidal comparison with simultaneous control of the squared
discrete gradient. No choice of a frequency cutoff occurs here. -/
theorem mesh_bounds {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (ifn : Integrable (fun x => (f x)^2)) (ign : Integrable (fun x => (g x)^2))
    {h : ℝ} (hh : 0 < h) {A : ℝ} (sum : HasSum (fun n : ℤ => (f (h*n))^2) A) :
    h*A ≤ (∫ x, (f x)^2) + h/2*((∫ x, (f x)^2)+(∫ x, (g x)^2)) ∧
    ∃ D : ℝ, HasSum (fun n : ℤ => (f (h*((n:ℝ)+1))-f (h*n))^2) D ∧ D ≤ h*(∫ x, (g x)^2) := by
  have nxt : HasSum (fun n : ℤ => (f (h*((n:ℝ)+1)))^2) A := by
    simpa only [Function.comp_def,Equiv.coe_addRight,Int.cast_add,Int.cast_one] using
      (Equiv.addRight (1:ℤ)).hasSum_iff.mpr sum
  constructor
  · have c := ifn.add ((ifn.add ign).const_mul (h/2))
    have comp := hasSum_le (sample_square df cg hh) ((sum.add nxt).mul_left (h/2))
      (grid_integral c hh)
    simp only [Pi.add_apply] at comp
    have iq : Integrable (fun x => f x ^ 2 + g x ^ 2) := ifn.add ign
    rw [integral_add ifn (iq.const_mul (h/2)),integral_const_mul,
      integral_add ifn ign] at comp
    linarith only [comp]
  · have aux := (grid_integral ign hh).mul_left h
    have d := Summable.of_nonneg_of_le (g := fun n : ℤ => (f (h*((n:ℝ)+1))-f (h*n))^2)
      (fun n => sq_nonneg _) (sample_diff df cg hh) aux.summable
    exact ⟨_,d.hasSum,hasSum_le (sample_diff df cg hh) d.hasSum aux⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.mesh_bounds
