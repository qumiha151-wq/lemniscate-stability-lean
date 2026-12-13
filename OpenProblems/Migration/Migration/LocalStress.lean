import Migration.ScalarFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem local_avg_bound {g : ℝ → ℝ} {B : ℝ}
    (b : ∀ x ∈ Icc 0 period, |g x| ≤ B) : |average g| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=period) (f:=g) (C:=B) (fun x hx => by
      rw [uIoc_of_le period_pos.le] at hx
      rw [Real.norm_eq_abs]
      exact b x (Ioc_subset_Icc_self hx))
  rw [average,abs_div,abs_of_pos period_pos,div_le_iff₀ period_pos]
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos period_pos] using h

private theorem local_avg_linear {f g : ℝ → ℝ} (S : ℝ)
    (hf : ContinuousOn f (Icc 0 period)) (hg : ContinuousOn g (Icc 0 period)) :
    average (fun x => S*f x-g x) = S*average f - average g := by
  unfold average
  have c : ContinuousOn (fun x => S*f x) (Icc 0 period) := continuousOn_const.mul hf
  rw [intervalIntegral.integral_sub (c.intervalIntegrable_of_Icc period_pos.le)
    (hg.intervalIntegrable_of_Icc period_pos.le),
    intervalIntegral.integral_const_mul,sub_div,mul_div_assoc]

theorem local_logRate {f H : ℝ → ℝ} {S e : ℝ}
    (sm : ContDiff ℝ ∞ f) (cH : Continuous H)
    (hH : ∀ x ∈ Icc 0 period, |S*stress f x-H x| ≤ e) :
    |S*logRate f - average H| ≤ e := by
  have b := local_avg_bound (g:=fun x => S*stress f x-H x) hH
  rw [local_avg_linear S (continuous_stress (sm.of_le (by decide))).continuousOn
    cH.continuousOn] at b
  exact b

/-- Centering the primitive controls its additive constant by its oscillation. -/
theorem local_scalarU {f H P K : ℝ → ℝ} {S e δ : ℝ}
    (sm : ContDiff ℝ ∞ f) (cH : Continuous H)
    (hH : ∀ x ∈ Icc 0 period, |S*stress f x-H x| ≤ e)
    (hP : ∀ x ∈ Icc 0 period, |S*(iteratedDeriv 1 f x*iteratedDeriv 2 f x)-P x| ≤ δ)
    (k0 : average K = 0)
    (dk : ∀ x ∈ Icc 0 period, HasDerivAt K (H x-average H) x)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |S*scalarU f x-(K x-P x)| ≤ 14*e+δ := by
  let g := fun y => S*integralStress f y - K y
  let d := fun y => S*(stress f y - average (stress f)) - (H y-average H)
  have dg (y : ℝ) (hy : y ∈ Icc 0 period) : HasDerivAt g (d y) y :=
    ((integralStress_deriv sm y).const_mul S).sub (dk y hy)
  have cg : ContinuousOn g (Icc 0 period) :=
    fun y hy => (dg y hy).continuousAt.continuousWithinAt
  have ck : ContinuousOn K (Icc 0 period) :=
    fun y hy => (dk y hy).continuousAt.continuousWithinAt
  have av : average g = S * average (integralStress f) := by
    unfold g
    rw [local_avg_linear S (integralStress_cont sm).continuousOn ck,
      k0,sub_zero]
  have slope (y : ℝ) (hy : y ∈ Icc 0 period) : ‖d y‖ ≤ 2*e := by
    rw [Real.norm_eq_abs,show d y =
      (S*stress f y - H y) - (S*logRate f - average H) by unfold d logRate; ring,two_mul]
    exact (abs_sub ..).trans (add_le_add (hH y hy) (local_logRate sm cH hH))
  have osc (y : ℝ) (hy : y ∈ Icc 0 period) : |g x - g y| ≤ 14*e := by
    have mv := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (dg z hz).hasDerivWithinAt) slope hy hx
    have dist : ‖x-y‖ ≤ period := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
    have len : period ≤ 7 := by unfold period; linarith only [Real.pi_lt_d4]
    rw [← Real.norm_eq_abs]
    exact mv.trans ((mul_le_mul_of_nonneg_left (dist.trans len)
      ((norm_nonneg _).trans (slope x hx))).trans_eq (by ring))
  have b := local_avg_bound (g:=fun y => g x - g y) osc
  have mid : average (fun y => g x - g y) = g x - S * average (integralStress f) := by
    rw [← av,average,average,intervalIntegral.integral_sub intervalIntegrable_const
      (cg.intervalIntegrable_of_Icc period_pos.le),intervalIntegral.integral_const,sub_zero,
      smul_eq_mul,sub_div,mul_div_cancel_left₀ _ period_pos.ne']
  rw [mid] at b
  rw [show S*scalarU f x-(K x-P x) = (g x - S * average (integralStress f)) -
    (S*(iteratedDeriv 1 f x*iteratedDeriv 2 f x)-P x) by unfold scalarU tangentRate g; ring]
  exact (abs_sub ..).trans (add_le_add b (hP x hx))

section Interpolation

variable {v w a b d₁ d₂ A B : ℝ}

private theorem local_abs {v a d A : ℝ} (hd : |v-a| ≤ d) (hA : |a| ≤ A) :
    |v| ≤ A+d := by
  rw [show v = a + (v-a) by ring]
  exact (abs_add_le ..).trans (add_le_add hA hd)

theorem product_interp (h₁ : |v-a| ≤ d₁) (h₂ : |w-b| ≤ d₂)
    (hA : |a| ≤ A) (hB : |b| ≤ B) :
    |v*w-a*b| ≤ d₁*(B+d₂)+A*d₂ := by
  rw [show v*w-a*b = (v-a)*w+a*(w-b) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h₁ (local_abs h₂ hB) (abs_nonneg _)
    ((abs_nonneg _).trans h₁)) (mul_le_mul hA h₂ (abs_nonneg _) ((abs_nonneg _).trans hA))

theorem stress_interp (h₁ : |v-a| ≤ d₁) (h₂ : |w-b| ≤ d₂)
    (hA : |a| ≤ A) (hB : |b| ≤ B) :
    |(w^2-v^4/2)-(b^2-a^4/2)| ≤ d₂*(2*B+d₂)+2*d₁*(A+d₁)^3 := by
  have pd := (abs_nonneg _).trans h₁
  have hv := local_abs h₁ hA
  have ha : |a| ≤ A+d₁ := hA.trans (le_add_of_nonneg_right pd)
  have sq : v^2+a^2 ≤ 2*(A+d₁)^2 := by
    simpa only [sq_abs, two_mul] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) hv 2)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2)
  rw [show (w^2-v^4/2)-(b^2-a^4/2) =
    (w-b)*(w+b)-(v-a)*(v+a)*(v^2+a^2)/2 by ring]
  apply (abs_sub ..).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul h₂ ((abs_add_le ..).trans
      (by linarith only [local_abs h₂ hB,hB])) (abs_nonneg _) ((abs_nonneg _).trans h₂)
  · rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (add_nonneg (sq_nonneg v) (sq_nonneg a)),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have sum : |v+a| ≤ 2*(A+d₁) := (abs_add_le ..).trans (by linarith only [hv,ha])
    have h' := mul_le_mul h₁ sum (abs_nonneg _) pd
    have h'' := mul_le_mul h' sq (add_nonneg (sq_nonneg v) (sq_nonneg a))
      ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h')
    exact (div_le_div_of_nonneg_right h'' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Interpolation
end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.local_logRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.local_scalarU
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.product_interp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.stress_interp
