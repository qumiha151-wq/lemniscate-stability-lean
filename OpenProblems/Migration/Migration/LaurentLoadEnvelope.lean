import Migration.LaurentFourthCap

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- Cauchy–Schwarz for the normalized arc measure, including zero-energy data. -/
theorem average_norm {P : ℝ → ℂ} (c : Continuous P) {b : ℝ} (hb : 0≤b)
    (e : circleEnergy P ≤ b^2) : (∫ x in (0:ℝ)..period, ‖P x‖) ≤ period*b := by
  let F := fun x => (‖P x‖:ℂ)
  have cf : Continuous F := Complex.continuous_ofReal.comp c.norm
  have h := circle_parseval cf
  have m := h.summable.le_tsum (0:ℤ) (fun _ _ => sq_nonneg _)
  rw [h.tsum_eq,coeff_zero] at m
  have hh : circleEnergy F = circleEnergy P := by simp [F,circleEnergy]
  rw [hh] at m
  have a := le_of_sq_le_sq (m.trans e) hb
  unfold F at a
  rw [intervalIntegral.integral_ofReal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos),
    Complex.norm_real,Real.norm_eq_abs,←div_eq_inv_mul,div_le_iff₀ period_pos,mul_comm b] at a
  exact (le_abs_self _).trans a

/-- The correction from closing the reference is spatially bounded by c.
Its entire cost is additive after taking the spatial RMS. -/
theorem load_envelope {P : ℝ → ℂ} (cp : Continuous P) {b c : ℝ} (hb : 0≤b) (hc : 0≤c)
    (e : circleEnergy P ≤ b^2) :
    (∫ x in (0:ℝ)..period, (‖P x‖ + c)^2) ≤ period*(b+c)^2 := by
  let g := fun x => ‖P x‖^2
  let f := fun x => 2*c*‖P x‖
  have cg : Continuous g := cp.norm.pow 2
  have cf : Continuous f := continuous_const.mul cp.norm
  have r (x : ℝ) : (‖P x‖+c)^2 = g x+f x+c^2 := by unfold g f; ring
  simp_rw [r]
  rw [intervalIntegral.integral_add (f:=fun x => g x+f x)
    ((cg.add cf).intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_add (cg.intervalIntegrable ..) (cf.intervalIntegrable ..),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have h : (∫ x in (0:ℝ)..period, g x) ≤ b^2*period := by
    apply (div_le_iff₀ period_pos).mp
    rw [div_eq_inv_mul]
    exact e
  unfold f
  rw [intervalIntegral.integral_const_mul]
  linarith only [h,mul_le_mul_of_nonneg_left (average_norm cp hb e) (by positivity : 0≤2*c)]

/-- The same source supplies integrated and instantaneous loads including
an arbitrary uniform geometric correction. The weight is in physical units. -/
theorem weighted_load {p : Series} {A c B : ℝ} (hB : 0≤B)
    (avg : (∫ t in (-1:ℝ)..1, source p t)/2 ≤ A)
    (sup : ∀ t, source p t ≤ 195*A) :
    (∫ t in (-1:ℝ)..1, B*(source p t+c))/2 ≤ B*(A+c) ∧
      ∀ t, B*(source p t+c) ≤ B*(195*A+c) := by
  refine ⟨?_,fun t => mul_le_mul_of_nonneg_left (add_le_add_left (sup t) c) hB⟩
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((source_cont p).intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left avg hB]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.load_envelope
#print axioms MigrationGeometry.RestartDuhamel.Laurent.weighted_load
