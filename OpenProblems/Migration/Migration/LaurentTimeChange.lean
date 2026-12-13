import Migration.LaurentTorusEnergy

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem energy_nonneg (f : ℝ → ℂ) : 0 ≤ circleEnergy f :=
  mul_nonneg (inv_nonneg.mpr Field.period_pos.le)
    (intervalIntegral.integral_nonneg Field.period_pos.le (fun _ _ => sq_nonneg _))

/-- Uniform physical time on [-1,1] costs at most π against the full phase average.
No evenness assumption and no quadrature nodes are required. -/
theorem cosine_average (E : ℝ → ℝ) (c : Continuous E) (pos : ∀ x, 0 ≤ E x) :
    (∫ t in (-1:ℝ)..1, E (Real.arccos t)) ≤ ∫ u in (0:ℝ)..Field.period, E u := by
  have pi := Real.pi_pos
  have ev := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi) (f:=Real.cos)
    (f':=fun u => -Real.sin u) (fun u _ => Real.hasDerivAt_cos u)
    Real.continuous_sin.neg.continuousOn (c.comp Real.continuous_arccos)
  simp only [Real.cos_zero,Real.cos_pi,Function.comp_apply,mul_neg,
    intervalIntegral.integral_neg] at ev
  rw [intervalIntegral.integral_symm (b:=1) (a:=-1),neg_inj] at ev
  rw [←ev]
  have h : Real.pi ≤ Field.period := by unfold Field.period; linarith
  calc
    _ ≤ ∫ u in (0:ℝ)..Real.pi, E u := by
      apply intervalIntegral.integral_mono_on pi.le
        ((((c.comp Real.continuous_arccos).comp Real.continuous_cos).mul
          Real.continuous_sin).intervalIntegrable ..) (c.intervalIntegrable ..)
      intro x hx
      change E (Real.arccos (Real.cos x)) * Real.sin x ≤ E x
      rw [Real.arccos_cos hx.1 hx.2]
      exact mul_le_of_le_one_right (pos x) (Real.sin_le_one x)
    _ ≤ _ := by
      rw [←intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 Real.pi) (c.intervalIntegrable Real.pi Field.period)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h (fun x _ => pos x))

def timeEnergy (p : Series) (t : ℝ) := circleEnergy (value p (Real.arccos t))

theorem timeEnergy_cont (p : Series) : Continuous (timeEnergy p) :=
  (slice_cont p).comp Real.continuous_arccos

theorem uniform_time_energy (p : Series) :
    (∫ t in (-1:ℝ)..1, timeEnergy p t) / 2 ≤ Real.pi * squareMass p := by
  have h := cosine_average _ (slice_cont p) (fun u => energy_nonneg _)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply h.trans
  rw [←torus_energy]
  unfold Field.period
  exact le_of_eq (by field_simp [Real.pi_ne_zero])

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.uniform_time_energy
