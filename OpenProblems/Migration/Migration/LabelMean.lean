import Migration.LabelAngle

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate ProjectedAngle
set_option maxHeartbeats 800000

variable {f : ℝ → ℝ} {g : ℂ}

private theorem continuous_residual (cf : Continuous f) (g : ℂ) :
    Continuous (fun x => direction (f x) - g) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp cf).mul continuous_const)).sub
    continuous_const

/-- Exact squared speed of a unit field after removing its mean. -/
theorem mean_variance (cf : Continuous f)
    (avg : (period:ℂ)*g = ∫ x in (0:ℝ)..period, direction (f x)) :
    (∫ x in (0:ℝ)..period, ‖direction (f x)-g‖^2) = period*(1-‖g‖^2) := by
  let h := fun x => direction (f x) - g
  have ch : Continuous h := continuous_residual cf g
  have ct : Continuous (fun x => direction (f x)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp cf).mul continuous_const)
  have zero : (∫ x in (0:ℝ)..period, h x) = 0 := by
    unfold h
    rw [intervalIntegral.integral_sub (ct.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, ←avg, sub_self]
  have orth : (∫ x in (0:ℝ)..period, inner ℝ g (h x)) = 0 := by
    change (∫ x in (0:ℝ)..period, (innerSL ℝ g) (h x)) = 0
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (ch.intervalIntegrable ..), zero, map_zero]
  calc
    _ = ∫ x in (0:ℝ)..period, (1-‖g‖^2) - 2*inner ℝ g (h x) := by
      apply intervalIntegral.integral_congr
      intro x _
      change ‖h x‖^2 = _
      have e := norm_add_sq_real g (h x)
      rw [show g + h x = direction (f x) by unfold h; ring,unit_direction] at e
      linarith only [e]
    _ = _ := by
      have ci : Continuous (fun x => inner ℝ g (h x)) := continuous_const.inner ch
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
        ((ci.const_mul 2).intervalIntegrable ..), intervalIntegral.integral_const_mul, orth,
        intervalIntegral.integral_const, smul_eq_mul,sub_zero,mul_zero,sub_zero]

theorem mean_factor (cf : Continuous f)
    (avg : (period:ℂ)*g = ∫ x in (0:ℝ)..period, direction (f x)) :
    (∫ x in (0:ℝ)..period, ‖direction (f x)-g‖) ≤ period*(1-‖g‖^2/2) := by
  have ch := (continuous_residual cf g).norm
  calc
    _ ≤ ∫ x in (0:ℝ)..period, 1/2 + (1/2)*‖direction (f x)-g‖^2 := by
      refine intervalIntegral.integral_mono_on period_pos.le (ch.intervalIntegrable ..)
        ((continuous_const.add ((ch.pow 2).const_mul _)).intervalIntegrable ..) ?_
      intro x _
      linarith only [sq_nonneg (1-‖direction (f x)-g‖)]
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ)/2)
        (g := fun x => (1/2)*‖direction (f x)-g‖^2) (continuous_const.intervalIntegrable ..)
        (((ch.pow 2).const_mul (1/2)).intervalIntegrable ..), intervalIntegral.integral_const_mul,
        mean_variance cf avg,intervalIntegral.integral_const, smul_eq_mul]
      ring

theorem mean_strict_of_miss (cf : Continuous f)
    (avg : (period:ℂ)*g = ∫ x in (0:ℝ)..period, direction (f x))
    (miss : ∃ x ∈ Icc (0:ℝ) period, direction (f x) ≠ g) : ‖g‖ < 1 := by
  obtain ⟨x,hx,ne⟩ := miss
  have h : 0 < ∫ t in (0:ℝ)..period, ‖direction (f t)-g‖^2 :=
    intervalIntegral.integral_pos period_pos ((continuous_residual cf g).norm.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨x,hx,pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2⟩
  rw [mean_variance cf avg] at h
  have hn := pos_of_mul_pos_right h period_pos.le
  nlinarith

/-- A continuous nonconstant angle must attain two values separated by a
strictly positive amount less than π, even when its total range exceeds 2π. -/
theorem mean_strict (cf : Continuous f)
    (avg : (period:ℂ)*g = ∫ x in (0:ℝ)..period, direction (f x))
    (pf : Function.Periodic f period) (nc : ∃ x y, f x ≠ f y) : ‖g‖ < 1 := by
  apply mean_strict_of_miss cf avg
  by_contra! eq
  have all (x : ℝ) : direction (f x) = g := by
    obtain ⟨y,hy,e⟩ := pf.exists_mem_Ico₀ period_pos x
    rw [e]
    exact eq y (Ico_subset_Icc_self hy)
  obtain ⟨x,y,lt⟩ : ∃ x y, f x < f y := by
    obtain ⟨x,y,ne⟩ := nc
    rcases ne.lt_or_gt with e|e
    · exact ⟨x,y,e⟩
    · exact ⟨y,x,e⟩
  obtain ⟨d,hd,du⟩ := exists_between (lt_min (sub_pos.mpr lt) Real.pi_pos)
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
    cf.continuousOn (show f x + d ∈ Icc (f x) (f y) from
      ⟨le_add_of_nonneg_right hd.le, by linarith [(lt_min_iff.mp du).1]⟩)
  have e : Complex.exp (d*Complex.I) = 1 := by
    have e' := (all z).trans (all x).symm
    unfold direction at e'
    rw [hz, Complex.ofReal_add, add_mul, Complex.exp_add] at e'
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (e'.trans (mul_one _).symm)
  have h := congrArg Complex.im e
  rw [Complex.exp_ofReal_mul_I_im,Complex.one_im] at h
  exact (Real.sin_pos_of_pos_of_lt_pi hd (lt_min_iff.mp du).2).ne' h

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_variance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_factor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_strict

