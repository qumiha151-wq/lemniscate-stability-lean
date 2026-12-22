import Migration.Carrier.Macro.InverseEstimates

/-! # Continuous synthesis and coefficient recovery with no extra frequency weights -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

theorem absolute_series (s : Summable (fun n => ‖w n‖)) (x : ℝ) :
    HasSum (fun n => w n * Frequency.mode 0 n x) (series 0 w x) :=
  (Summable.of_norm_bounded s (fun n => (term_norm 0 w n x).le)).hasSum

theorem absolute_cont (s : Summable (fun n => ‖w n‖)) :
    Continuous (series 0 w) :=
  continuous_tsum (fun n => continuous_const.mul (mode_cont 0 n))
    s (fun n x => (term_norm 0 w n x).le)

theorem absolute_cycle (s : Summable (fun n => ‖w n‖)) : Cyclic (series 0 w) := by
  intro x
  apply (absolute_series s (x+2*π)).unique
  apply (absolute_series s x).congr_fun
  intro n
  rw [mode_twist 0 n x,Frequency.phase,tone_zero,one_mul]

theorem absolute_cf (s : Summable (fun n => ‖w n‖)) :
    cf 0 (series 0 w) = w := by
  funext m
  have c : Continuous (fun x => conj (Frequency.mode 0 m x)) := (mode_cont 0 m).star
  have t := avg_product s c (mode_cont 0) (mode_norm 0) (absolute_series s)
  have h (f : ℝ → ℂ) : avg (fun x => f x * conj (Frequency.mode 0 m x)) = cf 0 f m := by
    unfold cf
    exact congrArg avg (funext fun x => mul_comm ..)
  simp only [h,cf_mode] at t
  rw [← t.tsum_eq,tsum_eq_single m]
  · simp
  intro n e
  simp [Pi.single_eq_of_ne (Ne.symm e)]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.absolute_cf
