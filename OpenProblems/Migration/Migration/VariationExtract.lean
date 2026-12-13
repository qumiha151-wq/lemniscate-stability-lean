import Migration.ContinuationHorizon
import Migration.AngularRealLaw

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open AngleRecovery PhysicalModes
set_option maxHeartbeats 900000

private def recoverWeight (n : ℤ) : ℝ := (1 + (n:ℝ)^2) / (1 + (n:ℝ)^4)

private theorem weight_pos (n : ℤ) : 0 < recoverWeight n := by
  unfold recoverWeight
  positivity

private theorem weight_sum : Summable recoverWeight := by
  let z := fun n : ℤ => if n = 0 then (1:ℝ) else 0
  have sz : Summable z := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
    intro n hn
    by_contra ne
    exact hn (by simp [z, show n ≠ 0 from ne])
  have sq := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  apply Summable.of_nonneg_of_le (fun n => (weight_pos n).le) _ (sz.add (sq.mul_left 2))
  intro n
  by_cases hn : n = 0
  · simp [z, hn, recoverWeight]
  have np : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  change recoverWeight n ≤ z n + 2 * (1 / (n:ℝ)^2)
  rw [show z n = 0 from if_neg hn, zero_add, mul_one_div, recoverWeight]
  apply (div_le_div_iff₀ (by positivity) np).mpr
  nlinarith only [sq_nonneg ((n:ℝ)^2 - 1)]

private def extendedInput (g : C(Icc (0:ℝ) period, ℝ)) (x : ℝ) : ℂ :=
  Complex.ofReal (IccExtend period_pos.le g x)

private theorem input_cont (g : C(Icc (0:ℝ) period, ℝ)) : Continuous (extendedInput g) :=
  Complex.continuous_ofReal.comp (continuous_IccExtend_iff.mpr g.continuous)

private def recoverMode (g : C(Icc (0:ℝ) period, ℝ)) (n : ℤ) : ℂ :=
  recoverWeight n • coeff (extendedInput g) n

private theorem mode_cap (g : C(Icc (0:ℝ) period, ℝ)) (n : ℤ) :
    ‖recoverMode g n‖ ≤ recoverWeight n * ‖g‖ := by
  rw [recoverMode, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos n)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos n).le
  apply coeff_bound
  intro s hs
  rw [extendedInput, Complex.norm_real, IccExtend_of_mem _ _ hs]
  exact g.norm_coe_le_norm _

private theorem recover_sum (g : C(Icc (0:ℝ) period, ℝ)) :
    Summable (fun n => ‖recoverMode g n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mode_cap g) (weight_sum.mul_right _)

private theorem plus_coeff {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun s => f s + g s) n = coeff f n + coeff g n := by
  simp only [coeff_integral, mul_add]
  rw [intervalIntegral.integral_add (f:=fun s => character n s * f s)
    (g:=fun s => character n s * g s) (((character_cont n).mul hf).intervalIntegrable ..)
    (((character_cont n).mul hg).intervalIntegrable ..), smul_add]

private def recoveredLinear : C(Icc (0:ℝ) period, ℝ) →ₗ[ℝ] Data where
  toFun g := ⟨recoverMode g, memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using recover_sum g)⟩
  map_add' g h := by
    apply Subtype.ext
    funext n
    have e : extendedInput (g+h) = fun s => extendedInput g s + extendedInput h s := by
      funext s
      exact Complex.ofReal_add (IccExtend period_pos.le g s) (IccExtend period_pos.le h s)
    change recoverMode (g+h) n = recoverMode g n + recoverMode h n
    unfold recoverMode
    rw [e, plus_coeff (input_cont g) (input_cont h), smul_add]
  map_smul' r g := by
    apply Subtype.ext
    funext n
    have e : extendedInput (r • g) = fun s => (r:ℂ) * extendedInput g s := by
      funext s
      exact Complex.ofReal_mul r (IccExtend period_pos.le g s)
    change recoverMode (r • g) n = r • recoverMode g n
    unfold recoverMode coeff
    rw [e, fourierCoeffOn.const_mul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    ring

/-- Recover the weighted angle data by applying a summable Fourier multiplier to
a continuous input on a single period. -/
def extractData : C(Icc (0:ℝ) period, ℝ) →L[ℝ] Data := by
  apply recoveredLinear.mkContinuous (∑' n, recoverWeight n)
  intro g
  have e : ‖recoveredLinear g‖ = ∑' n, ‖recoverMode g n‖ := by
    change ‖recoveredLinear g‖ = ∑' n, ‖recoveredLinear g n‖
    simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) (recoveredLinear g)
  rw [e, ← tsum_mul_right]
  exact (recover_sum g).tsum_le_tsum (mode_cap g) (weight_sum.mul_right _)

theorem extractData_apply (g : C(Icc (0:ℝ) period, ℝ)) (n : ℤ) :
    extractData g n = ((1 + (n:ℝ)^2) / (1 + (n:ℝ)^4)) •
      coeff (fun x => Complex.ofReal (IccExtend period_pos.le g x)) n := rfl

/-- A smooth periodic function is recovered exactly from its sum with its
fourth derivative on one closed period. -/
theorem extractData_eq (f : ℝ → ℝ) (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (g : C(Icc (0:ℝ) period, ℝ)) (hg : ∀ x, g x = f x + iteratedDeriv 4 f x) :
    extractData g = realData f pf sf := by
  let F := fun x => (f x:ℂ)
  have per : Function.Periodic F period := fun x => congrArg Complex.ofReal (pf x)
  have sm : ContDiff ℝ 4 F := (Complex.ofRealCLM.contDiff.comp sf).of_le (by decide)
  apply Subtype.ext
  funext n
  have ce : coeff (extendedInput g) n = coeff (fun x => F x + iteratedDeriv 4 F x) n := by
    rw [coeff_integral, coeff_integral]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le period_pos.le] at hx
    have ext : extendedInput g x = F x + iteratedDeriv 4 F x := by
      unfold extendedInput F
      rw [IccExtend_of_mem _ _ hx, hg, Complex.ofReal_add,
        cast_angular_jet (sf.of_le (by decide)) (le_refl 4)]
    exact congrArg (character n x * ·) ext
  change recoverWeight n • coeff (extendedInput g) n = (1+(n:ℝ)^2) • coeff F n
  rw [ce, plus_coeff sm.continuous (sm.continuous_iteratedDeriv 4 le_rfl),
    coeff_iterated_four per sm, recoverWeight, Complex.real_smul, Complex.real_smul]
  have nz : ((1 + (n:ℝ)^4 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_intCast] at nz ⊢
  field_simp

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.extractData_eq

