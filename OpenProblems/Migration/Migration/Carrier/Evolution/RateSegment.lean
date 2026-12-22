import Migration.Carrier.Evolution.PositiveCut

/-! # Average a slow spatial rate along a time segment, allowing either orientation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ}

structure Rate (c : ℝ × ℝ → ℝ) (A B d : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  period : ∀ t x, c (t,x+2*π) = c (t,x)
  pos : 0 < d
  lower : ∀ t ∈ Icc A B, ∀ x, 2*d ≤ c (t,x)

def along (c : ℝ × ℝ → ℝ) (s t x : ℝ) :=
  ∫ u in (0:ℝ)..1, c ((t-s)*u+s,x)

theorem integral_along (c : ℝ × ℝ → ℝ) (s t x : ℝ) :
    (∫ u in s..t, c (u,x)) = (t-s)*along c s t x := by
  by_cases h : t-s = 0
  · rw [h,zero_mul,sub_eq_zero.mp h,intervalIntegral.integral_same]
  unfold along
  rw [intervalIntegral.integral_comp_mul_add (fun u => c (u,x)) h s,
    mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem segment_mem (a : s ∈ Icc A B) (b : t ∈ Icc A B) (e : r ∈ Icc (0:ℝ) 1) :
    (t-s)*r+s ∈ Icc A B := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right a.1 (sub_nonneg.mpr e.2),
      mul_le_mul_of_nonneg_right b.1 e.1]
  · nlinarith only [mul_le_mul_of_nonneg_right a.2 (sub_nonneg.mpr e.2),
      mul_le_mul_of_nonneg_right b.2 e.1]

theorem Rate.along_lower (h : Rate c A B d) (a : s ∈ Icc A B) (b : t ∈ Icc A B)
    (x : ℝ) : 2*d ≤ along c s t x := by
  have v : Continuous (fun r : ℝ => c ((t-s)*r+s,x)) :=
    h.smooth.continuous.comp
      (((continuous_const.mul continuous_id).add continuous_const).prodMk continuous_const)
  have j := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    (intervalIntegrable_const (c := 2*d)) (v.intervalIntegrable ..)
    (fun r e => h.lower _ (segment_mem a b e) x)
  simpa only [along,intervalIntegral.integral_const,sub_zero,one_smul] using j

theorem Rate.along_period (h : Rate c A B d) (s t x : ℝ) :
    along c s t (x+2*π) = along c s t x := by simp only [along,h.period]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.integral_along
#print axioms MigrationGeometry.Carrier.Evolution.Rate.along_lower
#print axioms MigrationGeometry.Carrier.Evolution.Rate.along_period
