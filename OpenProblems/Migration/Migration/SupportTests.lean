import Migration.SupportMoments
import Migration.SupportEvaluation
import Migration.SupportPhase
import Migration.SupportTanRes
import Migration.SupportHeightRes
import Migration.SupportSquareRes

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

theorem differentiable_tangent : Differentiable ℝ tangent :=
  fun x=>(trial_deriv 3584 52 tanTable x).differentiableAt
theorem differentiable_H : Differentiable ℝ H :=
  fun x=>(trial_deriv 3584 52 heightTable x).differentiableAt
theorem differentiable_height : Differentiable ℝ height :=
  Complex.reCLM.differentiable.comp differentiable_H

theorem start_bound : ‖tangent 0-field 0‖≤2/(10:ℝ)^12 := by
  have v:tangent 0=qc (startR,startI) := by
    change tanTable.signal (-3584) 0/(2:ℂ)^52=_
    rw [at_origin,tangent_at_zero]
    norm_num [startR,startI,zpair,qc]
    ring
  rw [v,norm_sub_rev]
  exact field_origin_estimate

theorem average_trial (m:ℕ) (t:Table) (h:moment true (-(m:ℤ)) t=(0,0)) :
    average (trialPrimitive m 52 t)=0 := by
  have eq:=mean_signal t (-(m:ℤ))
  rw [h] at eq
  simp only [zpair,Int.cast_zero,zero_mul,add_zero] at eq
  unfold average trialPrimitive
  rw [intervalIntegral.integral_div,←smul_div_assoc]
  change average (t.signal (-(m:ℤ)))/(2:ℂ)^52=0
  rw [eq,zero_div]

theorem tangent_mean : average tangent=0 := average_trial _ _ tangent_mean_zero
theorem height_mean : (∫x in (0:ℝ)..PhysicalModes.period,height x)=0 := by
  have mean:average H=0:=average_trial _ _ height_mean_zero
  have integral:(∫x in (0:ℝ)..PhysicalModes.period,H x)=0 := by
    rw [average,smul_eq_zero] at mean
    exact mean.resolve_left (inv_ne_zero PhysicalModes.period_pos.ne')
  have e:=Complex.reCLM.intervalIntegral_comp_comm (a:=0) (b:=PhysicalModes.period)
    (μ:=volume) (differentiable_H.continuous.intervalIntegrable ..)
  change (∫x in (0:ℝ)..PhysicalModes.period,Complex.reCLM (H x))=0
  rw [e,integral,map_zero]

theorem tangent_rate (idn:tanPolynomial.1.poly=0 ∧ tanPolynomial.2.poly=0) (x:ℝ) :
    ‖deriv tangent x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*tangent x‖≤12/(10:ℝ)^9 := by
  rw [tangent_defect idn,norm_div,norm_pow]
  have b:=tanRes.signal_norm_le (-4084) x
  rw [tanResMass] at b
  norm_num at b ⊢
  linarith

theorem height_rate (idn:heightPolynomial.1.poly=0 ∧ heightPolynomial.2.poly=0) (x:ℝ) :
    |deriv height x-8*((tangent x).im-(average tangent).im)|≤2/(10:ℝ)^9 := by
  have eq:=height_defect_raw idn x
  have c : conjTable.signal (-3584) x/(2:ℂ)^52=star (tangent x) := by
    rw [reflect_signal conjugate_rows]
    simp [tangent,trialPrimitive]
  rw [c] at eq
  have dr : deriv height x=(deriv H x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (differentiable_H x).hasDerivAt).deriv
  have e:=Complex.abs_re_le_norm (deriv H x+4*Complex.I*(tangent x-star (tangent x)))
  rw [eq] at e
  have bound : ‖heightRes.signal (-3584) x/(2:ℂ)^52‖≤2/(10:ℝ)^9 := by
    rw [norm_div,norm_pow]
    have b:=heightRes.signal_norm_le (-3584) x
    rw [heightResMass] at b
    norm_num at b ⊢
    linarith
  have reEq:=congrArg Complex.re eq
  simp [Complex.mul_re,Complex.mul_im] at reEq
  rw [dr,tangent_mean,Complex.zero_im,sub_zero]
  rw [show (deriv H x).re-8*(tangent x).im=(heightRes.signal (-3584) x/(2:ℂ)^52).re from by
    linear_combination reEq]
  exact e.trans bound

theorem height_cap (idn:squarePolynomial.1.poly=0 ∧ squarePolynomial.2.poly=0) (x:ℝ) :
    height x≤223/1000+2/10000 := by
  have c:=reflect_signal square_rows x
  have imag:(G x).im=0 := by
    have z:G x=star (G x) := by
      change squareTable.signal (-1536) x/(2:ℂ)^52=star (squareTable.signal (-1536) x/(2:ℂ)^52)
      conv_lhs => rw [c]
      simp
    have im:=congrArg Complex.im z
    simp only [Complex.star_def,Complex.conj_im] at im
    linarith
  have e:=square_defect_raw idn x
  have norm:‖squareRes.signal (-3584) x/(1000*(2:ℂ)^104)‖≤2/(10000:ℝ) := by
    rw [norm_div,norm_mul,norm_pow]
    have b:=squareRes.signal_norm_le (-3584) x
    rw [squareResMass] at b
    norm_num at b ⊢
    linarith
  have lo:-(2/(10000:ℝ))≤(223/1000-H x-(G x)^2:ℂ).re := by
    apply (abs_le.mp ((Complex.abs_re_le_norm _).trans (e ▸ norm))).1
  change (H x).re≤_
  simp [pow_two,Complex.mul_re,imag] at lo
  nlinarith only [lo,sq_nonneg (G x).re]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
