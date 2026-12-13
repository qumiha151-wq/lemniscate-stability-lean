import Migration.KernelShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open Laurent

variable {F : ℝ → ℂ} {a : ℤ → ℝ}

theorem sample_sum (c : Continuous F) (e : ∀ n, coeff F n = (a n : ℂ)) :
    HasSum (fun n => (a n)^2) (circleEnergy F) := by
  simpa only [e, Complex.norm_real,Real.norm_eq_abs,sq_abs] using circle_parseval c

theorem damp_energy (c : Continuous F) (e : ∀ n, coeff F n = (a n : ℂ))
    {D : ℝ} (ds : HasSum (fun n => (a (n+1)-a n)^2) D) (q : ℝ) :
    circleEnergy (damp q F) = (1-q)^2 * circleEnergy F + q*D := by
  have l := sample_sum c e
  have r : HasSum (fun n => (a (n+1))^2) (circleEnergy F) :=
    (Equiv.addRight (1:ℤ)).hasSum_iff.mpr l
  have lhs : HasSum (fun n => ‖coeff (damp q F) (n+1)‖^2) (circleEnergy (damp q F)) :=
    (Equiv.addRight (1:ℤ)).hasSum_iff.mpr (circle_parseval (damp_cont c q))
  have rhs := ((r.mul_left (1-q)).sub (l.mul_left (q*(1-q)))).add (ds.mul_left q)
  rw [show (1-q)^2 * circleEnergy F + q*D =
    (1-q)*circleEnergy F - q*(1-q)*circleEnergy F + q*D by ring]
  apply lhs.unique
  apply rhs.congr_fun
  intro n
  rw [coeff_damp c, e, e, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.sample_sum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.damp_energy
