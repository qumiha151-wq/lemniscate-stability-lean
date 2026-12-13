import Migration.ResponseGrowth

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow PhysicalModes

/-- Scaling each arclength derivative by its order preserves periodicity.
The ordinary label derivative introduces the local speed. -/
theorem scaled_jets (Y : ℝ → ℂ) (z : ℝ → ℝ)
    (sy : ContDiff ℝ ∞ Y) (reg : ∀ x, deriv Y x ≠ 0) (py : Function.Periodic Y period)
    (sz : ContDiff ℝ ∞ z) (pz : Function.Periodic z period) (σ : ℝ) :
    let q := fun n : ℕ => fun x => σ^n * scalarArcJet Y z n x
    (∀ n : ℕ, Continuous (q n)) ∧ (∀ n, Function.Periodic (q n) period) ∧
      ∀ n x, HasDerivAt (q n) (speed Y x * σ^n * scalarArcJet Y z (n+1) x) x := by
  have p (n : ℕ) : Function.Periodic (scalarArcJet Y z n) period := by
    induction n with
    | zero => exact pz
    | succ n ih =>
      exact arcDerivative_periodic sy py
        ((scalarArcJet_smooth sy reg sz n).differentiable (by simp)) ih
  refine ⟨fun n => continuous_const.mul (scalarArcJet_smooth sy reg sz n).continuous,
    fun n x => congrArg (fun a => σ^n * a) (p n x),?_⟩
  intro n x
  apply ((scalarArcJet_hasDerivAt sy reg sz n x).const_mul (σ^n)).congr_deriv
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.scaled_jets
