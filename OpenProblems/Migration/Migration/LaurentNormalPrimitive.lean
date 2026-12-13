import Migration.LaurentSliceEnergy

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem coeff_zero (f : ℝ → ℂ) :
    coeff f 0 = period⁻¹ • ∫ x in 0..period, f x := by
  change fourierCoeffOn Field.period_pos f _ = _
  simp [Field.coeff_integral, Field.wave, one_div, period, Field.period]

theorem constant_coeff (z : ℂ) (n : ℤ) :
    coeff (fun _ => z) n = if n=0 then z else 0 := by
  change fourierCoeffOn Field.period_pos _ _ = _
  rw [show (fun _ : ℝ => z) = (fun x => z * Field.wave 0 x) by simp [Field.wave],
    fourierCoeffOn.const_mul,Field.coeff_wave]
  by_cases hn : n=0 <;> simp [hn]

/-- Normalized primitive of a continuous forcing on one circle. -/
structure MeanPrimitive (f P : ℝ → ℂ) : Prop where
  edge : P period = P 0
  zero : coeff P 0 = 0
  slope : ∀ x, HasDerivAt P (f x - coeff f 0) x

def rawIntegral (f : ℝ → ℂ) (x : ℝ) := ∫ y in 0..x, f y - coeff f 0
def centeredIntegral (f : ℝ → ℂ) (x : ℝ) := rawIntegral f x - coeff (rawIntegral f) 0

theorem centered_spec {f : ℝ → ℂ} (c : Continuous f) :
    MeanPrimitive f (centeredIntegral f) := by
  have a : Continuous (fun x => f x - coeff f 0) := c.sub continuous_const
  have d (x : ℝ) : HasDerivAt (rawIntegral f) (f x - coeff f 0) x :=
    intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable 0 x)
      a.stronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt
  have cr : Continuous (rawIntegral f) :=
    continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  refine ⟨?_,?_,fun x => (d x).sub_const _⟩
  · have h : rawIntegral f period = 0 := by
      unfold rawIntegral
      rw [intervalIntegral.integral_sub (c.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const,
        sub_zero,coeff_zero, smul_smul,mul_inv_cancel₀ period_pos.ne',one_smul,sub_self]
    unfold centeredIntegral
    rw [h,show rawIntegral f 0=0 by simp [rawIntegral]]
  · unfold centeredIntegral
    rw [coeff_sub cr continuous_const,constant_coeff,if_pos rfl,sub_self]

theorem MeanPrimitive.cont {f P : ℝ → ℂ} (pr : MeanPrimitive f P) : Continuous P :=
  continuous_iff_continuousAt.mpr fun x => (pr.slope x).continuousAt

/-- The zero mode is paid for once. The primitive uses only the orthogonal
complement where division by a nonzero frequency is contractive. -/
theorem MeanPrimitive.energy {f P : ℝ → ℂ} (pr : MeanPrimitive f P) (c : Continuous f) :
    ‖coeff f 0‖^2 + circleEnergy P ≤ circleEnergy f := by
  have L := (hasSum_ite_eq (0:ℤ) (‖coeff f 0‖^2)).add (circle_parseval pr.cont)
  have R := circle_parseval c
  rw [← L.tsum_eq, ← R.tsum_eq]
  refine L.summable.tsum_le_tsum (fun n => ?_) R.summable
  by_cases hn : n=0
  · simp [hn,pr.zero]
  have h := coeff_space n pr.edge pr.slope (c.sub continuous_const)
  rw [coeff_sub c continuous_const,constant_coeff, if_neg hn,sub_zero] at h
  rw [if_neg hn,zero_add,h,norm_mul,norm_mul,Complex.norm_I,one_mul]
  have lower : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,←Int.cast_abs]
    exact_mod_cast (show (1:ℤ)≤|n| by have hh := abs_pos.mpr hn; omega)
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) lower) 2

theorem phase_energy (f T : ℝ → ℂ) (unit : ∀ x, ‖T x‖=1) :
    circleEnergy (fun x => T x * f x) = circleEnergy f := by
  simp [circleEnergy,unit]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.centered_spec
#print axioms MigrationGeometry.RestartDuhamel.Laurent.MeanPrimitive.energy
