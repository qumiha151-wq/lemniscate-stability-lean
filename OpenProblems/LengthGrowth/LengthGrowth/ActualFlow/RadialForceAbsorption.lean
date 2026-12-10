import LengthGrowth.ActualFlow.RadialPolynomialBounds
import LengthGrowth.ActualFlow.RadialMixedProduct
import LengthGrowth.ActualFlow.RadialFiniteAbsorption
import LengthGrowth.ActualFlow.RadialSmoothSpectra

noncomputable section
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Coefficients

theorem slice_has_all_moments {m : ℝ} (hm : 0<m) {F : ℝ → ℂ}
    (sm : ContDiff ℝ ∞ F) (per : Function.Periodic F period) (j : ℕ) : hasMoment m j F := by
  have reg := smooth_spectral_regularity hm j (fun _ => F) (sm.continuous.comp continuous_snd)
    (fun _ => sm) (fun _ => per) (((contDiff_infty.mp sm (j+2)).continuous_iteratedDeriv (j+2) le_rfl).comp continuous_snd)
  exact reg.atTime 0

theorem polynomial_periodic (terms : List JetTerm) (m : ℝ) {H : ℝ → ℂ} (per : Function.Periodic H period) :
    Function.Periodic (polynomialField terms m H) period := by
  have jets (j : ℕ) : Function.Periodic (angularJet m H j) period := by
    intro x
    simp only [angularJet,iterated_periodic per j x]
  have row (e : JetTerm) : Function.Periodic (jetRow e m H) period := by
    intro x
    simp only [jetRow,jets _ x]
  induction terms with
  | nil => intro x;rfl
  | cons e l ih => exact (row e).add ih

private theorem quotient_budget (m : ℝ) (q : ℕ) {F Q D : ℝ → ℂ} (cQ : Continuous Q)
    (cD : Continuous D) (cF : Continuous F)
    (sq : hasMoment m q Q) (sd : hasMoment m q (fun x => D x*F x))
    (identity : ∀x,2*(1+D x)*F x=Q x) :
    moment m q F≤moment m q Q/2+moment m q (fun x=>D x*F x) := by
  have f : F = fun x => (1/2:ℝ) • Q x + (-1:ℝ) • (D x*F x) := by
    funext x
    rw [←identity x]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hq := moment_smul m (1/2) q Q sq
  have hd := moment_smul m (-1) q (fun x => D x*F x) sd
  have plus := (moment_add m q (cQ.const_smul (1/2:ℝ)) ((cD.mul cF).const_smul (-1:ℝ)) hq.1 hd.1).2
  change moment m q (fun x=>(1/2:ℝ) • Q x +(-1:ℝ) • (D x*F x)) ≤
    moment m q (fun x=>(1/2:ℝ) • Q x)+moment m q (fun x=>(-1:ℝ) • (D x*F x)) at plus
  rw [hq.2,hd.2] at plus
  calc
    moment m q F = _ := congrArg (moment m q) f
    _ ≤ _ := by
      rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),abs_neg,abs_one,one_mul] at plus
      linarith only [plus]

/-- The actual Fourier integral of the full nonlinear forcing is absorbable
once its pointwise polynomial identity is supplied. This identity is the
exact rational polar-force identity checked for the real geometric jets. -/
theorem force_absorption_of_identity {m : ℝ} (hm : 0<m) (H F : ℝ → ℂ)
    (sm : ContDiff ℝ ∞ H) (per : Function.Periodic H period)
    (smoothF : ContDiff ℝ ∞ F) (perF : Function.Periodic F period)
    (small : moment m 1 H ≤ basinRadius)
    (identity : ∀x,2*(1+polynomialField denominatorTerms m H x)*F x=polynomialField jetTerms m H x) :
    moment m 1 F ≤ moment m 5 H /512 := by
  let D:=polynomialField denominatorTerms m H
  let Q:=polynomialField jetTerms m H
  have regular := slice_has_all_moments hm sm per
  have small' : moment m 1 H≤1/8 := small.trans (by norm_num [basinRadius])
  have od (e) (he:e∈denominatorTerms) : 1≤e.degree ∧ e.excess≤0 := by
    have t := List.all_eq_true.mp denominator_orders e he
    simpa only [decide_eq_true_eq,Nat.le_zero] using t
  have oq (e) (he:e∈jetTerms) : 2≤e.degree ∧ e.excess≤3 := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp jet_orders e he
  have bd0 := polynomial_moment_bound m H per sm regular small' denominatorTerms 1 0 0 (by decide) od (by decide)
  have bd1 := polynomial_moment_bound m H per sm regular small' denominatorTerms 1 1 0 (by decide) od (by decide)
  have bq0 := polynomial_moment_bound m H per sm regular small' jetTerms 2 0 3 (by decide) oq (by decide)
  have bq1 := polynomial_moment_bound m H per sm regular small' jetTerms 2 1 3 (by decide) oq (by decide)
  have den : (polynomialMajorant 1 denominatorTerms:ℝ)≤128 := by exact_mod_cast denominator_budget
  have num : (polynomialMajorant 2 jetTerms:ℝ)≤3072 := by exact_mod_cast numerator_budget
  have d0 : moment m 0 D ≤ 128*moment m 1 H := by
    simpa using bd0.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right den (moment_nonneg m 1 H))
      (pow_nonneg (moment_nonneg m 1 H) _))
  have d1 : moment m 1 D ≤ 128*moment m 2 H := by
    simpa using bd1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right den (moment_nonneg m 2 H))
      (pow_nonneg (moment_nonneg m 1 H) _))
  have q0 : moment m 0 Q ≤ 3072*moment m 1 H*moment m 4 H := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using bq0.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right num (moment_nonneg m 4 H)) (by simp [moment_nonneg]))
  have q1 : moment m 1 Q ≤ 3072*moment m 1 H*moment m 5 H := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using bq1.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right num (moment_nonneg m 5 H)) (by simp [moment_nonneg]))
  have mixed := mixed_product m (polynomial_continuous denominatorTerms m sm) smoothF.continuous
    (polynomial_periodic denominatorTerms m per) perF bd0.1 bd1.1
    (slice_has_all_moments hm smoothF perF 0) (slice_has_all_moments hm smoothF perF 1)
  have quasi (q) (sq : hasMoment m q Q) (sdf : hasMoment m q (fun x=>D x*F x)) :=
    quotient_budget m q (polynomial_continuous jetTerms m sm) (polynomial_continuous denominatorTerms m sm)
      smoothF.continuous sq sdf identity
  have interp := moment_interpolation (fun n => weight (coverFreq m n)) (fun n => ‖coeff H n‖)
    (fun n => by unfold weight; positivity) (fun _ => norm_nonneg _) (fun j _ => regular j)
  apply absorb_finite_identity small (moment_nonneg m 1 H) (moment_nonneg m 5 H) (moment_nonneg m 2 H)
    (moment_nonneg m 0 F) (moment_nonneg m 1 F) d0 d1 q0 q1 interp
  · linarith only [quasi 0 bq0.1 mixed.1.1,mixed.2.1]
  · linarith only [quasi 1 bq1.1 mixed.1.2,mixed.2.2]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.force_absorption_of_identity
