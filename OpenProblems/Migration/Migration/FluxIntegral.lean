import Migration.LocalFinal

noncomputable section
open MeasureTheory Finset
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
set_option backward.isDefEq.respectTransparency false

/-- Time average over [-1,1] of the spatial mean square. The constant
spatial coefficient is evaluated after squaring the real part. -/
def moment (p : Series) : ℝ :=
  let q := dcS (sqS (reS p))
  (∑ j ∈ range (degree q + 1),
    atPower q j * ((1 - (-1:ℝ)^(j+1))/((j:ℝ)+1))) / 2

private theorem moment_slice (p : Series) (y : ℝ) :
    average (fun x => (realVal p y x)^2) =
      powerSum (atPower (dcS (sqS (reS p)))) (degree (dcS (sqS (reS p)))) y := by
  rw [← as_power _ le_rfl y,dc_real]
  apply congrArg average
  funext x
  simp only [realVal,sqS,val_prodS,val_reS,← Complex.ofReal_mul,Complex.ofReal_re,sq]

private theorem power_integral (j : ℕ) :
    (∫ y in (-1:ℝ)..1, y^j) = (1 - (-1:ℝ)^(j+1))/((j:ℝ)+1) := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => t^(j+1)) (((j:ℝ)+1)*x^j) x := by
    apply ((hasDerivAt_id' x).pow (j+1)).congr_deriv
    simp
  have c : Continuous (fun x : ℝ => ((j:ℝ)+1)*x^j) := continuous_const.mul
    (continuous_id.pow j)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (fun x _ => d x) (c.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,one_pow] at eq
  rw [eq_div_iff (by positivity),mul_comm]
  exact eq

private theorem time_integral (c : ℕ → ℝ) (n : ℕ) :
    (∫ y in (-1:ℝ)..1, powerSum c n y) =
      ∑ j ∈ range (n+1), c j * ((1 - (-1:ℝ)^(j+1))/((j:ℝ)+1)) := by
  unfold powerSum
  rw [intervalIntegral.integral_finsetSum (f := fun j y => c j * y^j)
    (fun j _ => (continuous_const.mul (continuous_id.pow j)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul,power_integral]

theorem moment_eq (p : Series) :
    (∫ y in (-1:ℝ)..1, average (fun x => (realVal p y x)^2))/2 = moment p := by
  simp_rw [moment_slice,time_integral]
  rfl

theorem moment_rescale (p : Series) {S : ℝ} (hs : 0 < S) :
    (∫ s in (0:ℝ)..S, average (fun x => (realVal p (1-2*s/S) x)^2)) = S*moment p := by
  let F := fun y => average (fun x => (realVal p y x)^2)
  change (∫ s in (0:ℝ)..S, F (1-2*s/S)) = _
  have h (s : ℝ) : 2*s/S = (2/S)*s := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_mul F (show (2:ℝ)/S ≠ 0 by positivity),
    mul_zero,sub_zero,div_mul_cancel₀ _ hs.ne',show (1:ℝ)-2 = -1 by norm_num,
    smul_eq_mul,inv_div,← moment_eq]
  unfold F
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.moment_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.moment_rescale
