import Migration.ReferenceHeightMean

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open PhysicalModes

private theorem mean_comparison {P:ℝ→ℂ} (cP:Continuous P) {e:ℝ}
    (bound:∀x∈Icc 0 PhysicalModes.period,‖field x-P x‖≤e) : ‖discarded-average P‖≤e:=by
  have cf:Continuous field:=by
    have ct:Continuous initialAngle:=(raw_smooth referenceModes).continuous
    unfold field GeometricRate.direction
    fun_prop
  have pos:=PhysicalModes.period_pos
  have est:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=PhysicalModes.period)
    (f:=fun x=>field x-P x) (C:=e) (fun x hx=>by
      rw [uIoc_of_le pos.le] at hx
      exact bound x (Ioc_subset_Icc_self hx))
  rw [sub_zero,abs_of_pos pos] at est
  rw [discarded,average,average,←smul_sub,←intervalIntegral.integral_sub
    (f:=field) (g:=P) (cf.intervalIntegrable ..) (cP.intervalIntegrable ..),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ pos).mpr est

/-- Three finite Fourier tests give a positive height for every physical
    point of the reflected, translated and exactly closed initial curve. -/
theorem support_of_tests (P:ℝ→ℂ) (H:ℝ→ℝ) (dp:Differentiable ℝ P) (dh:Differentiable ℝ H)
    (start:‖P 0-field 0‖≤2/(10:ℝ)^12)
    (ode:∀x∈Icc 0 PhysicalModes.period,
      ‖deriv P x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*P x‖≤12/(10:ℝ)^9)
    (mean:(∫x in 0..PhysicalModes.period,H x)=0)
    (rate:∀x∈Icc 0 PhysicalModes.period,
      |deriv H x-8*((P x).im-(average P).im)|≤2/(10:ℝ)^9)
    (cap:∀x∈Icc 0 PhysicalModes.period,H x≤223/1000+2/10000)
    (u:ℝ) : 1/1000≤(curve u).im := by
  have len:PhysicalModes.period≤7:=by
    unfold PhysicalModes.period
    linarith only [Real.pi_lt_d4]
  let e:ℝ:=86/(10:ℝ)^9
  have tangent (x:ℝ) (hx:x∈Icc 0 PhysicalModes.period) : ‖field x-P x‖≤e:=by
    rw [norm_sub_rev]
    have b:=tangent_comparison P dp start ode hx
    dsimp [e]
    linarith only [b,hx.2,len]
  have avg:=mean_comparison dp.continuous tangent
  let C:ℝ:=16*e+2/(10:ℝ)^9
  have err (x:ℝ) (hx:x∈Icc 0 PhysicalModes.period):
      |8*((field x).im-discarded.im)-deriv H x|≤C:=by
    have a:=Complex.abs_im_le_norm (field x-P x)
    have b:=Complex.abs_im_le_norm (discarded-average P)
    rw [Complex.sub_im] at a b
    obtain ⟨a₁,a₂⟩:=abs_le.mp (a.trans (tangent x hx))
    obtain ⟨b₁,b₂⟩:=abs_le.mp (b.trans avg)
    obtain ⟨r₁,r₂⟩:=abs_le.mp (rate x hx)
    dsimp [C]
    apply abs_le.mpr
    constructor
    · linear_combination 8*a₁ + 8*b₂ + r₂
    · linear_combination 8*a₂ + 8*b₁ + r₁
  have ch:Continuous unreflectedHeight:=continuous_iff_continuousAt.mpr
    (fun x=>(height_derivative x).continuousAt)
  have zero:(∫x in 0..PhysicalModes.period,unreflectedHeight x-H x)=0:=by
    rw [intervalIntegral.integral_sub (ch.intervalIntegrable ..) (dh.continuous.intervalIntegrable ..),
      height_integral_zero,mean,sub_zero]
  obtain ⟨x,hx,eq⟩:=periodic.exists_mem_Ico₀ PhysicalModes.period_pos u
  have m:=Ico_subset_Icc_self hx
  have nonneg:0≤C:=by norm_num [C,e]
  have h:=zero_mean_range (f:=fun y=>unreflectedHeight y-H y)
    (fun y=>(height_derivative y).sub (dh y).hasDerivAt) zero nonneg err m
  have l:=mul_le_mul_of_nonneg_left len nonneg
  rw [eq,actual_height]
  change |unreflectedHeight x-H x|≤C*PhysicalModes.period at h
  have upper:unreflectedHeight x-H x≤C*7:=(le_abs_self _).trans (h.trans l)
  dsimp [C,e] at upper
  linarith only [upper,cap x m]

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.support_of_tests
