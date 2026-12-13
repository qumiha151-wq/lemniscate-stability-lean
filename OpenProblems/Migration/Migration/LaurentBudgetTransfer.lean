import Migration.LaurentSourceBudget
import Migration.LaurentInverseTime
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- Recover a sufficient joint Laurent bound from the existing uniform-time RMS. -/
theorem archived_mass {p : Series} {A : ℝ} (clock : CosineClock p)
    (deg : ∀ k ∈ p.support, |k.1| ≤ 80)
    (rms : (∫ t in (-1:ℝ)..1, timeEnergy p t)/2 ≤ A^2) :
    squareMass p ≤ 216 * A^2 := by
  have h := inverse_time_energy (J:=80) clock deg
  norm_num at h
  have nn : 0≤squareMass p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [h, rms, mul_le_mul_of_nonneg_right Real.pi_gt_three.le nn, sq_nonneg A]

/-- Simultaneous transport and smoothing bounds, directly in the normalization
of the stored residual input. The moving frame can vary with the time slice. -/
theorem archived_budget {p : Series} {A : ℝ} (pos : 0<A) (clock : CosineClock p)
    (deg : ∀ k ∈ p.support, |k.1| ≤ 80)
    (rms : (∫ t in (-1:ℝ)..1, timeEnergy p t)/2 ≤ A^2) :
    Continuous (source p) ∧ (∫ t in (-1:ℝ)..1, source p t)/2 ≤ 30*A ∧
    (∀ t, 0 ≤ source p t ∧ source p t ≤ (13/2)*(30*A)) ∧
    ∀ (t : ℝ) (T : ℝ → ℂ), Continuous T → (∀ x, ‖T x‖=1) →
      let f := fun x => T x * value p (Real.arccos t) x
      MeanPrimitive f (centeredIntegral f) ∧
      ‖coeff f 0‖^2 + circleEnergy (centeredIntegral f) ≤ source p t ^ 2 :=
  one_budget (by positivity) deg ((archived_mass clock deg rms).trans
    (by nlinarith only [sq_nonneg A]))

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.archived_budget
