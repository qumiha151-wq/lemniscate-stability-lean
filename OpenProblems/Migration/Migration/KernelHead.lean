import Migration.ClockworkFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
set_option backward.isDefEq.respectTransparency false

private def poly (t : ℝ) : ℝ := 1-t+t^2/2-t^3/6+t^4/24

/-- Multiplying by the positive exponential leaves a derivative with just
the fourth power. This upper bound holds on the whole positive half-line. -/
private theorem exp_upper {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ poly t := by
  have rate (x : ℝ) : HasDerivAt (fun y => Real.exp y * poly y)
      (Real.exp x * (x^4/24)) x := by
    have a := hasDerivAt_id' x
    apply ((Real.hasDerivAt_exp x).mul ((((a.const_sub 1).add
      ((a.pow 2).div_const 2)).sub ((a.pow 3).div_const 6)).add
        ((a.pow 4).div_const 24))).congr_deriv
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have inc : Monotone (fun y => Real.exp y * poly y) := by
    apply monotone_of_deriv_nonneg (fun x => (rate x).differentiableAt)
    intro x
    rw [(rate x).deriv]
    positivity
  have h := inc ht
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  simpa [poly] using h

private theorem integrate {f g p : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (le : ∀ x, f x ≤ g x) (rate : ∀ x, HasDerivAt p (g x) x) :
    (∫ x in (0:ℝ)..1, f x) ≤ p 1 - p 0 := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => rate x)
    (cg.intervalIntegrable (0:ℝ) 1)]
  exact intervalIntegral.integral_mono_on zero_le_one (cf.intervalIntegrable ..)
    (cg.intervalIntegrable ..) (fun x _ => le x)

theorem head_zero_tight : (∫ x in (0:ℝ)..1, Real.exp (-2*x^4)) ≤ 7547/9945 := by
  let p := fun x : ℝ => x - 2/5*x^5 + 2/9*x^9 - 4/39*x^13 + 2/51*x^17
  apply le_trans (b := p 1 - p 0)
  · apply integrate (g := fun x => poly (2*x^4)) (by fun_prop) (by unfold poly; fun_prop)
    · intro x
      rw [neg_mul]
      exact exp_upper (by positivity)
    intro x
    have a := hasDerivAt_id' x
    apply ((((a.sub ((a.pow 5).const_mul (2/5))).add ((a.pow 9).const_mul (2/9))).sub
      ((a.pow 13).const_mul (4/39))).add ((a.pow 17).const_mul (2/51))).congr_deriv
    unfold poly
    ring
  · norm_num [p]

theorem head_two_tight : (∫ x in (0:ℝ)..1, x^2 * Real.exp (-2*x^4)) ≤ 11563/65835 := by
  let p := fun x : ℝ => x^3/3 - 2/7*x^7 + 2/11*x^11 - 4/45*x^15 + 2/57*x^19
  apply le_trans (b := p 1 - p 0)
  · apply integrate (g := fun x => x^2 * poly (2*x^4)) (by fun_prop) (by unfold poly; fun_prop)
    · intro x
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left (exp_upper (by positivity)) (sq_nonneg _)
    intro x
    have a := hasDerivAt_id' x
    apply ((((((a.pow 3).div_const 3).sub ((a.pow 7).const_mul (2/7))).add
      ((a.pow 11).const_mul (2/11))).sub ((a.pow 15).const_mul (4/45))).add
      ((a.pow 19).const_mul (2/57))).congr_deriv
    unfold poly
    ring
  · norm_num [p]

theorem head_zero : (∫ x in (0:ℝ)..1, Real.exp (-2*x^4)) ≤ 153/200 :=
  head_zero_tight.trans (by norm_num)

theorem head_two : (∫ x in (0:ℝ)..1, x^2 * Real.exp (-2*x^4)) ≤ 177/1000 :=
  head_two_tight.trans (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.head_zero_tight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.head_two_tight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.head_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.head_two
