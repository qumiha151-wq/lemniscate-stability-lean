import Migration.ClockworkFinal

noncomputable section
open Set MeasureTheory AddCircle TopologicalSpace
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes
set_option backward.isDefEq.respectTransparency false

/-- Synthesis with the same normalization as the native phase coefficients. -/
def synth (a : ℤ → ℂ) (x : ℝ) : ℂ := ∑' n, a n * Field.wave n x

variable {a : ℤ → ℂ}

theorem synth_cont (s : Summable (fun n => ‖a n‖)) : Continuous (synth a) := by
  apply continuous_tsum (f := fun n x => a n * Field.wave n x) _ s
  · intro n x
    rw [norm_mul, Field.norm_wave, mul_one]
  · intro n
    unfold Field.wave
    fun_prop

theorem synth_per (_s : Summable (fun n => ‖a n‖)) : Function.Periodic (synth a) period := by
  intro x
  change (∑' n, a n * Field.wave n (x + Field.period)) = ∑' n, a n * Field.wave n x
  simp only [← Field.fourier_wave, AddCircle.coe_add_period]

theorem synth_coeff (s : Summable (fun n => ‖a n‖)) (n : ℤ) : coeff (synth a) n = a n := by
  let f : ℤ → C(ℝ,ℂ) := fun k =>
    ⟨fun x => Field.wave (-n) x * (a k * Field.wave k x), by unfold Field.wave; fun_prop⟩
  let K : Compacts ℝ := ⟨uIcc 0 period,isCompact_uIcc⟩
  have bound (k : ℤ) : ‖(f k).restrict (K : Set ℝ)‖ ≤ ‖a k‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖Field.wave (-n) x * (a k * Field.wave k x)‖ ≤ ‖a k‖
    rw [norm_mul,Field.norm_wave,one_mul,norm_mul,Field.norm_wave,mul_one]
  have hs : Summable (fun k => ‖(f k).restrict (K : Set ℝ)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) bound s
  have hi := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    (a := 0) (b := period) (f := f) hs
  have sum (x : ℝ) : (∑' k, f k x) = Field.wave (-n) x * synth a x := tsum_mul_left
  simp_rw [sum] at hi
  have weighted : HasSum (fun k => coeff (fun x => a k * Field.wave k x) n)
      (coeff (synth a) n) := by
    simpa only [coeff, Field.coeff_integral, f, ContinuousMap.coe_mk]
      using hi.const_smul (1/period : ℝ)
  have term (k : ℤ) : coeff (fun x => a k * Field.wave k x) n =
      a k * Pi.single (M := fun _ => ℂ) k 1 n :=
    (fourierCoeffOn.const_smul (Field.wave k) (a k) n period_pos).trans
      (congrArg (fun z : ℂ => a k*z) (Field.coeff_wave k n))
  rw [← weighted.tsum_eq]
  simp_rw [term]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne (Ne.symm hk)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.synth_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.synth_per
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.synth_coeff
