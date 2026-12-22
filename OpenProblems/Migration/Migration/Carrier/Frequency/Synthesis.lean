import Migration.Carrier.Frequency.RapidModes

/-! # Periodic synthesis in the cell convention from the circle Fourier theorem -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

local instance cellPositive : Fact (0 < 2*π) := ⟨by positivity⟩

theorem mode_fourier (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2*π)) = mode 0 n x := by
  rw [fourier_coe_apply,mode,tone,add_zero]
  congr 1
  push_cast
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

def circleLift (p : Cyclic f) (c : Continuous f) : C(AddCircle (2*π),ℂ) where
  toFun := Function.Periodic.lift p
  continuous_toFun := c.quotient_lift _

theorem circle_coe (p : Cyclic f) (c : Continuous f) (x : ℝ) : circleLift p c x = f x :=
  Function.Periodic.lift_coe p x

theorem circle_cf (p : Cyclic f) (c : Continuous f) :
    fourierCoeff ⇑(circleLift p c) = cf 0 f := by
  funext n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,Complex.real_smul]
  simp only [fourier_neg,mode_fourier,smul_eq_mul,circle_coe,cf,avg]

theorem synthesize (p : Cyclic f) (c : Continuous f) (s : Summable (cf 0 f)) (x : ℝ) :
    HasSum (fun n => cf 0 f n * mode 0 n x) (f x) := by
  rw [← circle_cf p c] at s
  have a := has_pointwise_sum_fourier_series_of_summable s (x : AddCircle (2*π))
  simpa only [circle_cf p c,circle_coe,mode_fourier,smul_eq_mul] using a

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.circle_cf
#print axioms MigrationGeometry.Carrier.Frequency.synthesize
