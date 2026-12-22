import Migration.Carrier.Frequency.FourierEntry

/-! # Fourier localization applies also to finite sections with coefficients extended by zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {U V z : ℤ → ℂ} {n l : ℤ}

def MatrixEq (U V : ℤ → ℂ) (ξ μ : ℝ) (z : ℤ → ℂ) :=
  ∀ n, z n ≠ 0 → HasSum (fun l => entry U V ξ n l * z (n-l))
    (((μ - freq ξ n ^ 4 : ℝ) : ℂ) * z n)

def UnitMass (z : ℤ → ℂ) := HasSum (fun n => ‖z n‖^2) 1

theorem UnitMass.bound (h : UnitMass z) (n : ℤ) : ‖z n‖ ≤ 1 := by
  have e := h.summable.le_tsum n (fun j _ => sq_nonneg _)
  rw [h.tsum_eq] at e
  nlinarith

theorem Rapid.smear_sum {K : ℤ → ℝ} (a : Rapid K) (b : UnitMass z) (n : ℤ) :
    HasSum (fun l => K l * ‖z (n-l)‖) (smear K (fun m => ‖z m‖) n) := by
  have d : Summable K := by simpa using a.summable 0
  exact (d.of_nonneg_of_le (fun l => mul_nonneg (a.nn l) (norm_nonneg _))
    (fun l => mul_le_of_le_one_right (a.nn l) (b.bound _))).hasSum

theorem MatrixEq.envelope (e : MatrixEq U V ξ μ z) (d : Rapid (major U V))
    (b : UnitMass z) : Envelope (major U V) ξ μ (fun n => ‖z n‖) := by
  refine ⟨fun n => norm_nonneg _,b.bound,fun n => ?_⟩
  by_cases h : z n = 0
  · rw [h,norm_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun l => mul_nonneg (d.nn _) (norm_nonneg _))
  have s := (e n h).norm_le_of_bounded
    ((d.smear_sum b n).mul_left ((1+freq ξ n)^2)) (fun l => by
      rw [norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (entry_bound ..) (norm_nonneg _))
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at s

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.UnitMass.bound
#print axioms MigrationGeometry.Carrier.Frequency.MatrixEq.envelope
