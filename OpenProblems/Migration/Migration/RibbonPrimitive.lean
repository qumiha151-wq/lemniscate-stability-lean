import Migration.GridFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Laurent

private theorem coeff_real_zero {f : ℝ → ℝ} (cf : Continuous f) :
    coeff (fun x => (f x : ℂ)) 0 = (average f : ℂ) := by
  have h := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := period)
    (cf.intervalIntegrable ..)
  simp only [Complex.ofRealCLM_apply] at h
  rw [Laurent.coeff_zero, Complex.real_smul, h, average, Complex.ofReal_div,
    Complex.ofReal_inv, div_eq_inv_mul]

private theorem integral_centered {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x in (0:ℝ)..period, f x - average f) = 0 := by
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, average,
    mul_div_cancel₀ _ period_pos.ne', sub_self]


def ramp (f : ℝ → ℝ) (x : ℝ) := integralStress f x - average (integralStress f)

theorem ramp_cont {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) : Continuous (ramp f) :=
  (integralStress_cont sm).sub continuous_const

/-- A proposed primitive can be checked by differentiation. -/
structure Trial (P : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ P
  cont : Continuous (deriv P)
  edge : P period = P 0
  mean : average P = 0

variable {P f : ℝ → ℝ} {m H : ℝ} (h : Trial P) (sm : ContDiff ℝ ∞ f)
  (test : ∀ x ∈ Icc 0 period, |stress f x - m - deriv P x| ≤ H)

include h in
theorem Trial.mean_deriv : (∫ x in (0:ℝ)..period, deriv P x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (h.diff x).hasDerivAt)
    (h.cont.intervalIntegrable ..),h.edge,sub_self]

include h sm in
theorem Trial.mean_error :
    average (fun x => stress f x - m - deriv P x) = logRate f - m := by
  have c := continuous_stress (sm.of_le (by decide))
  have q : Continuous (fun x => stress f x - m) := c.sub continuous_const
  rw [average,intervalIntegral.integral_sub (q.intervalIntegrable ..)
    (h.cont.intervalIntegrable ..),h.mean_deriv,sub_zero,intervalIntegral.integral_sub
    (c.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ period_pos.ne']
  rfl

include h sm test in
theorem Trial.bound : |logRate f - m| ≤ H := by
  have c : Continuous (fun x => stress f x - m - deriv P x) :=
    ((continuous_stress (sm.of_le (by decide))).sub continuous_const).sub h.cont
  have t : ‖coeff (fun x => ((stress f x - m - deriv P x:ℝ):ℂ)) 0‖ ≤ H :=
    mean_cap fun x hx => by rw [Complex.norm_real,Real.norm_eq_abs]; exact test x hx
  rw [coeff_real_zero c,h.mean_error sm,Complex.norm_real,Real.norm_eq_abs] at t
  exact t

include h sm in
theorem Trial.primitive :
    MeanPrimitive (fun x => ((stress f x - m - deriv P x:ℝ):ℂ))
      (fun x => ((ramp f x-P x:ℝ):ℂ)) := by
  have cs := continuous_stress (sm.of_le (by decide))
  have ci := integralStress_cont sm
  have c : Continuous (fun x => stress f x - m - deriv P x) :=
    (cs.sub continuous_const).sub h.cont
  constructor
  · simp only [ramp,h.edge,integralStress,integral_centered cs,intervalIntegral.integral_same]
  · have g : Continuous (fun x => ramp f x - P x) := (ramp_cont sm).sub h.diff.continuous
    have d : (∫ x in (0:ℝ)..period, P x) = 0 := by
      have v := h.mean
      rw [average,div_eq_zero_iff] at v
      exact v.resolve_right period_pos.ne'
    have rm : (∫ x in (0:ℝ)..period, ramp f x) = 0 := integral_centered ci
    rw [coeff_real_zero g,average,intervalIntegral.integral_sub ((ramp_cont sm).intervalIntegrable ..)
      (h.diff.continuous.intervalIntegrable ..),rm,d,
      sub_zero,zero_div,Complex.ofReal_zero]
  · intro y
    rw [coeff_real_zero c,h.mean_error sm,←Complex.ofReal_sub]
    apply (((integralStress_deriv sm y).sub_const (average (integralStress f))).sub
      (h.diff y).hasDerivAt).ofReal_comp.congr_deriv
    rw [logRate]
    push_cast
    ring

include h sm test in
theorem Trial.compare (hn : 0 ≤ H) {x : ℝ} (hx : x ∈ Icc 0 period) :
    |ramp f x - P x| ≤ 16*H := by
  have c : Continuous (fun x => stress f x - m - deriv P x) :=
    ((continuous_stress (sm.of_le (by decide))).sub continuous_const).sub h.cont
  have q := (h.primitive (m:=m) sm).cap (Complex.continuous_ofReal.comp c) hn
    (fun y hy => by rw [Complex.norm_real,Real.norm_eq_abs];exact test y hy) hx
  rwa [Complex.norm_real,Real.norm_eq_abs] at q

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ramp_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Trial.mean_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Trial.mean_error
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Trial.bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Trial.primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Trial.compare
