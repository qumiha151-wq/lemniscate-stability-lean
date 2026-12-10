import Migration.RestartFieldCoefficient
import Migration.RestartFieldDifferential

noncomputable section
open Set AddCircle
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

theorem field_periodic (a:Spectrum h) (t:Icc (0:ℝ) h) :
    Function.Periodic (field a t) period := by
  intro s
  apply tsum_congr
  intro n
  simp only [term,←fourier_wave,AddCircle.coe_add_period]

/-- A continuous periodic physical field with these coefficients equals its
reconstruction on the entire real line. -/
theorem field_of_coeff (a:Spectrum h) (t:Icc (0:ℝ) h) (g:ℝ→ℂ) (cg:Continuous g)
    (pg:Function.Periodic g period) (ag:∀n,a n t=fourierCoeffOn period_pos g n) :
    g=field a t := by
  let _ : Fact (0<period) := ⟨period_pos⟩
  have ends : g 0=g period := by simpa only [zero_add] using (pg 0).symm
  let G : C(AddCircle period,ℂ) := ⟨liftIco period 0 g,liftIco_zero_continuous ends cg.continuousOn⟩
  have cf (n:ℤ) : fourierCoeff G n=a n t := by
    rw [ag]
    change fourierCoeff (liftIco period 0 g) n=fourierCoeffOn period_pos g n
    convert! (fourierCoeff_liftIco_eq (T:=period) (a:=0) g n) using 2
    simp
  have sum : Summable (fourierCoeff G) := by
    simp_rw [show fourierCoeff G=(fun n=>a n t) from funext cf]
    exact (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>(a n).norm_coe_le_norm t)
      (abs_summable a)).of_norm
  have fundamental (s:ℝ) (hs:s∈Ico 0 period) : g s=field a t s := by
    have cp:=(has_pointwise_sum_fourier_series_of_summable sum (s:AddCircle period)).tsum_eq.symm
    change liftIco period 0 g (s:AddCircle period)=(∑' n:ℤ,fourierCoeff G n • fourier n (s:AddCircle period)) at cp
    rw [liftIco_zero_coe_apply hs] at cp
    simpa only [cf,smul_eq_mul,fourier_wave,term,field] using cp
  funext s
  have per : Function.Periodic (fun y=>g y-field a t y) period := pg.sub (field_periodic a t)
  obtain ⟨y,hy,eqn⟩:=per.exists_mem_Ico₀ period_pos s
  apply sub_eq_zero.mp
  exact eqn.trans (sub_eq_zero.mpr (fundamental y hy))

/-- The actual continuous periodic angle is recovered directly from its
weighted physical coefficients. No independent equality of angles is assumed. -/
theorem angle_of_weighted_coeff (x:Spectrum h) (t:Icc (0:ℝ) h) (g:ℝ→ℂ)
    (cg:Continuous g) (pg:Function.Periodic g period)
    (weighted:∀n:ℤ,x n t=(1+(n:ℝ)^2) • fourierCoeffOn period_pos g n) :
    g=AngularReality.reconstructedAngle x t := by
  refine (field_of_coeff (angleSpectrum x) t g cg pg (fun n=>?_)).trans (funext (angle_field x t))
  change plainSymbol n*x n t=_
  rw [weighted]
  unfold plainSymbol
  rw [Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    one_div_mul_cancel (by positivity : (1+(n:ℝ)^2)≠0),Complex.ofReal_one,one_mul]

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.angle_of_weighted_coeff
