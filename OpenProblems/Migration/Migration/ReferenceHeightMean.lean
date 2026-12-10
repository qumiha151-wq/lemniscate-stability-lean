import Migration.ReferenceTangentComparison

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open GeometricRate PhysicalModes MaterialOrbit.Forward

def unreflectedHeight (x:ℝ):=8*((primitive x).im-(average primitive).im)

theorem actual_height (x:ℝ) : (curve x).im=9/40-unreflectedHeight x := by
  change (center-(8:ℂ)*primitive x).im=_
  simp [center,unreflectedHeight,Complex.mul_im]
  ring

private theorem cont_field : Continuous field:=by
  have ct:Continuous initialAngle:=(raw_smooth referenceModes).continuous
  unfold field direction
  fun_prop

private theorem primitive_derivative (x:ℝ):HasDerivAt primitive (field x-discarded) x:=by
  change HasDerivAt (fun y:ℝ=>(∫s in 0..y,field s)-(y:ℂ)*discarded) (field x-discarded) x
  have f:=intervalIntegral.integral_hasDerivAt_right (cont_field.intervalIntegrable 0 x)
    (cont_field.stronglyMeasurable.stronglyMeasurableAtFilter ..) cont_field.continuousAt
  simpa only [one_mul,Complex.ofReal_one,Pi.sub_def,id_eq] using
    f.sub ((hasDerivAt_id x).ofReal_comp.mul_const discarded)

private theorem cont_primitive:Continuous primitive:=continuous_iff_continuousAt.mpr
  (fun x=>(primitive_derivative x).continuousAt)

theorem height_derivative (x:ℝ):HasDerivAt unreflectedHeight (8*((field x).im-discarded.im)) x := by
  exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (primitive_derivative x)).sub_const
    (average primitive).im).const_mul 8

private theorem average_im (f:ℝ→ℂ) (cf:Continuous f):
    (average f).im=PhysicalModes.period⁻¹*(∫x in 0..PhysicalModes.period,(f x).im):=by
  have e:=Complex.imCLM.intervalIntegral_comp_comm (a:=0) (b:=PhysicalModes.period)
    (μ:=volume) (cf.intervalIntegrable ..)
  change Complex.imCLM (PhysicalModes.period⁻¹ • (∫x in 0..PhysicalModes.period,f x)) = _
  rw [map_smul,←e]; rfl

theorem height_integral_zero : (∫x in 0..PhysicalModes.period,unreflectedHeight x)=0:=by
  simp only [unreflectedHeight,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (f:=fun x=>(primitive x).im) (g:=fun _=>(average primitive).im)
    ((Complex.continuous_im.comp cont_primitive).intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,average_im primitive cont_primitive,
    mul_inv_cancel_left₀ PhysicalModes.period_pos.ne',sub_self,mul_zero]

/-- Two zero-mean profiles with a controlled derivative difference have a
    uniform difference bound on the entire physical period. -/
theorem zero_mean_range {f v:ℝ→ℝ} (df:∀x,HasDerivAt f (v x) x)
    (zero:(∫x in 0..PhysicalModes.period,f x)=0) {L:ℝ} (pos:0≤L)
    (bound:∀x∈Icc 0 PhysicalModes.period,|v x|≤L) {x:ℝ}
    (hx:x∈Icc 0 PhysicalModes.period):|f x|≤L*PhysicalModes.period:=by
  have cf:Continuous f:=continuous_iff_continuousAt.mpr (fun y=>(df y).continuousAt)
  have P:=PhysicalModes.period_pos
  have localBound (y:ℝ) (hy:y∈uIoc 0 PhysicalModes.period):‖f x-f y‖≤L*PhysicalModes.period:=by
    rw [uIoc_of_le P.le] at hy
    have h:= (convex_Icc (0:ℝ) PhysicalModes.period).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _=>(df z).hasDerivWithinAt) (fun z hz=>bound z hz) (Ioc_subset_Icc_self hy) hx
    have dist:|x-y|≤PhysicalModes.period:=abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    exact h.trans (mul_le_mul_of_nonneg_left dist pos)
  have est:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=PhysicalModes.period) localBound
  rw [intervalIntegral.integral_sub (f:=fun _=>f x) (g:=f) intervalIntegrable_const
    (cf.intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,zero,sub_zero,
    smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos P] at est
  exact (mul_le_mul_iff_right₀ P).mp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using est)

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.height_integral_zero
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.zero_mean_range
