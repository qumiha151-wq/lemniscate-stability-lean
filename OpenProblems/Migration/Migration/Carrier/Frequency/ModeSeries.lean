import Migration.Carrier.Frequency.SeriesDerivative

/-! # Floquet series with all polynomial moments give continuous quasiperiodic functions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {z : ℤ → ℂ} {n : ℤ}

def series (ξ : ℝ) (z : ℤ → ℂ) (x : ℝ) := ∑' n, z n * mode ξ n x
def nextCoeff (ξ : ℝ) (z : ℤ → ℂ) (n : ℤ) := symbol ξ n * Complex.I * z n

theorem term_norm (ξ : ℝ) (z : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    ‖z n * mode ξ n x‖ = ‖z n‖ := by rw [norm_mul,mode_norm,mul_one]

theorem mode_twist (ξ : ℝ) (n : ℤ) : Twisted ξ (mode ξ n) := by
  intro x
  change tone _ _ = _
  rw [tone_shift,show tone (n+ξ) (2*π) = _ from mode_cycle ξ n,mul_comm]
  rfl

theorem Fast.sum (s : Fast z) (ξ x : ℝ) : HasSum (fun n => z n * mode ξ n x) (series ξ z x) :=
  (Summable.of_norm_bounded s.summable_norm (fun n => (term_norm ξ z n x).le)).hasSum

theorem Fast.continuous (s : Fast z) (ξ : ℝ) : Continuous (series ξ z) :=
  continuous_tsum (fun n => continuous_const.mul (mode_cont ξ n))
    s.summable_norm (fun n x => (term_norm ξ z n x).le)

theorem Fast.twist (s : Fast z) (ξ : ℝ) : Twisted ξ (series ξ z) := by
  intro x
  apply (s.sum ξ (x+2*π)).unique
  apply ((s.sum ξ x).mul_left (phase ξ)).congr_fun
  intro n
  rw [mode_twist ξ n x,mul_left_comm]

theorem freq_wt (h : |ξ| ≤ 1) (n : ℤ) : freq ξ n ≤ wt n :=
  (abs_add_le ..).trans (by unfold wt; linarith)

theorem Fast.next (s : Fast z) (h : |ξ| ≤ 1) : Fast (nextCoeff ξ z) := by
  refine ⟨fun _ => norm_nonneg _,fun k => ?_⟩
  apply (s.summable (k+1)).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _))
  intro n
  rw [nextCoeff,norm_mul,norm_mul,Complex.norm_I,mul_one,symbol_norm,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (freq_wt h n) (norm_nonneg _))
    (pow_nonneg (wt_pos _).le _)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Fast.sum
#print axioms MigrationGeometry.Carrier.Frequency.Fast.continuous
#print axioms MigrationGeometry.Carrier.Frequency.Fast.twist
#print axioms MigrationGeometry.Carrier.Frequency.Fast.next
