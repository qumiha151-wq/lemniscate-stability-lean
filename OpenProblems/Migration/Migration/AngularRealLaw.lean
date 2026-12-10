import Migration.AngularShortTime
import Migration.AngularConservation
import Migration.RestartFieldAngular

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open AngularReality

theorem cast_angular_jet {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k (fun s => (f s:ℂ)) = (fun s => ((iteratedDeriv k f s:ℝ):ℂ)) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext s
    rw [iteratedDeriv_succ]
    exact ((sm.differentiable_iteratedDeriv k (by exact_mod_cast (show k < 4 by omega)) s).hasDerivAt.ofReal_comp).deriv

theorem spectral_first_two {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (realPhase : reconstructedAngle x t = fun s => (f s:ℂ)) :
    Field.field (Field.tangentRate x) t = (fun s => ((iteratedDeriv 1 f s:ℝ):ℂ)) ∧
    Field.field (Field.secondRate x) t = (fun s => ((iteratedDeriv 2 f s:ℝ):ℂ)) := by
  have one := funext (fun s => (Field.first_angle_deriv x t s).deriv)
  have two := funext (fun s => (Field.second_angle_deriv x t s).deriv)
  constructor
  · rw [←one,realPhase,←cast_angular_jet sm (by decide : 1≤4)]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  · rw [←two,←one,realPhase,←cast_angular_jet sm (by decide : 2≤4)]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]

private theorem mean_cast (f : ℝ → ℝ) : Field.spaceMean (fun s => (f s:ℂ)) = (average f:ℂ) := by
  rw [Field.spaceMean,average,intervalIntegral.integral_ofReal,Complex.real_smul]
  push_cast
  ring

private def centered (f : ℝ → ℝ) (s : ℝ) := integralStress f s-average (integralStress f)

private theorem integral_stress_derivative {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) (s : ℝ) :
    HasDerivAt (integralStress f) (stress f s-average (stress f)) s := by
  have c := (continuous_stress sm).sub (continuous_const (y:=average (stress f)))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem spectral_primitive {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (realPhase : reconstructedAngle x t = fun s => (f s:ℂ)) :
    Field.field (Field.primitive (Field.stressSpectrum x)) t =
      (fun s => ((integralStress f s-average (integralStress f):ℝ):ℂ)) := by
  obtain ⟨one,two⟩ := spectral_first_two x t f sm realPhase
  have stress_eq : Field.field (Field.stressSpectrum x) t = fun s => (stress f s:ℂ) := by
    funext s
    rw [Field.stress_field,one,two,stress]
    push_cast
    rfl
  have cont : Continuous (integralStress f) := continuous_iff_continuousAt.mpr
    (fun s => (integral_stress_derivative sm s).continuousAt)
  symm
  apply Field.primitive_actual
  · intro s
    rw [stress_eq,mean_cast]
    simpa only [Complex.ofReal_sub] using
      (((integral_stress_derivative sm s).sub_const (average (integralStress f))).ofReal_comp)
  · change Field.spaceMean (fun s => (centered f s:ℂ)) = 0
    rw [mean_cast]
    have zero : average (centered f) = 0 := by
      unfold centered average
      rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      field_simp [PhysicalModes.period_pos.ne']
      ring
    rw [zero,Complex.ofReal_zero]

/-- A real Fourier trajectory has the geometric scalar phase rate pointwise. -/
theorem spectral_phase_rate {h : ℝ} (x y : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (realPhase : reconstructedAngle x t = fun s => (f s:ℂ))
    (four : iteratedDeriv 4 (reconstructedAngle x t)=Field.field y t) (s : ℝ) :
    Field.field (angleRhs x-y) t s = (phaseRate f s:ℂ) := by
  obtain ⟨one,two⟩ := spectral_first_two x t f sm realPhase
  have sub : Field.field (angleRhs x-y) t s = Field.field (angleRhs x) t s-Field.field y t s := by
    rw [Field.field,Field.field,Field.field,←(Field.term_summable _ t s).of_norm.tsum_sub
      (Field.term_summable y t s).of_norm]
    apply tsum_congr
    intro n
    change ((angleRhs x n t)-(y n t))*_=_*_-_*_
    ring
  rw [sub,Field.polynomial_field,one,two,spectral_primitive x t f sm realPhase,←four,realPhase,
    cast_angular_jet sm (le_refl 4),phaseRate]
  push_cast
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.spectral_phase_rate
