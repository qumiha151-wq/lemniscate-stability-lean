import Migration.ClockworkFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def damp (q : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 - (q:ℂ) * direction x) * F x

theorem damp_cont {F : ℝ → ℂ} (c : Continuous F) (q : ℝ) :
    Continuous (damp q F) := by unfold damp direction; fun_prop

private theorem move (F : ℝ → ℂ) (q : ℝ) (n : ℤ) :
    coeff (fun x => (q:ℂ)*direction x*F x) (n+1) = (q:ℂ)*coeff F n := by
  have eq (x : ℝ) : Field.wave (-(n+1)) x * ((q:ℂ)*direction x*F x) =
      (q:ℂ)*(Field.wave (-n) x * F x) := by
    have e : Field.wave (-(n+1)) x * direction x = Field.wave (-n) x := by
      rw [Field.wave, direction, ← Complex.exp_add,Field.wave]
      congr 1
      push_cast
      ring
    rw [← e]
    ring
  unfold coeff
  rw [Field.coeff_integral,Field.coeff_integral]
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,Complex.real_smul,Complex.real_smul]
  ring

theorem coeff_damp {F : ℝ → ℂ} (c : Continuous F) (q : ℝ) (n : ℤ) :
    coeff (damp q F) (n+1) = coeff F (n+1) - (q:ℂ)*coeff F n := by
  rw [← move F q n, show damp q F = fun x => F x - q*direction x*F x by
    funext x; unfold damp; ring]
  exact coeff_sub c (by unfold direction; fun_prop) _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.damp_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.coeff_damp
