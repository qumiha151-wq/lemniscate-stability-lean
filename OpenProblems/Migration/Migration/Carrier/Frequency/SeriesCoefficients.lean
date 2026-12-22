import Migration.Carrier.Frequency.SmoothSeries

/-! # Pointwise reconstruction, coefficient extraction and uniqueness in one Floquet fiber -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {z : ℤ → ℂ} {n : ℤ}
local instance sectionPositive : Fact (0 < 2*π) := ⟨by positivity⟩

theorem cf_mode (ξ : ℝ) (n m : ℤ) : cf ξ (mode ξ n) m = (Pi.single n 1 : ℤ → ℂ) m := by
  rw [← fourierCoeff_fourier (T := 2*π),fourierCoeff_eq_intervalIntegral _ _ 0,
    zero_add,Complex.real_smul,cf,avg]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [fourier_neg,mode_fourier,smul_eq_mul]
  rw [mode_split ξ m,mode_split ξ n,map_mul,mul_mul_mul_comm, tone_conj,← tone_add,
    neg_add_cancel,tone_zero,mul_one]

theorem Fast.coeff (s : Fast z) (ξ : ℝ) : cf ξ (series ξ z) = z := by
  funext m
  have c : Continuous (fun x => conj (mode ξ m x)) := (mode_cont ξ m).star
  have t := avg_product s.summable_norm c (mode_cont ξ) (mode_norm ξ) (s.sum ξ)
  have h (f : ℝ → ℂ) : avg (fun x => f x * conj (mode ξ m x)) = cf ξ f m := by
    unfold cf
    exact congrArg avg (funext fun _ => mul_comm ..)
  simp only [h,cf_mode] at t
  rw [← t.tsum_eq,tsum_eq_single m]
  · simp
  intro n e
  simp [Pi.single_eq_of_ne (Ne.symm e)]

theorem unique_cf {f g : ℝ → ℂ} (q : Twisted ξ f) (c : Continuous f)
    (p : Twisted ξ g) (d : Continuous g) (j : ∀ n, cf ξ f n = cf ξ g n) : f = g := by
  have h := toCell_eq q c p d j
  unfold toCell at h
  have b := ContinuousMap.toLp_injective _ h
  funext x
  have a := congrArg (fun w : C(AddCircle (2*π),ℂ) => w x) b
  simp only [circle_coe] at a
  rw [← remod ξ f x,← remod ξ g x,a]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.cf_mode
#print axioms MigrationGeometry.Carrier.Frequency.Fast.coeff
#print axioms MigrationGeometry.Carrier.Frequency.unique_cf
