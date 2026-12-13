import Migration.ContinuationDissipation
import Migration.ContinuationControl
import Migration.ContinuationForcing

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


theorem jet_interpolation {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (j : ℕ) :
    (jetEn (j+1) f)^2 ≤ jetEn j f * jetEn (j+2) f := by
  have a := Flow.interval_integral_mul_sq_le (smooth_jet sm j) (smooth_jet sm (j+2)) period_pos.le
  rw [jet_parts sm per sm per j (j+1),neg_sq] at a
  simpa only [jetEn,pow_two] using a

theorem coercive_fourth {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {B : ℝ} (he : jetEn 1 f ≤ B) :
    (jetEn 2 f)^3 ≤ B^2 * jetEn 4 f := by
  have hj := jetEn_nonneg 3 f
  have hy := jetEn_nonneg 2 f
  have hd := jetEn_nonneg 4 f
  rcases hy.eq_or_lt with zero|pos
  · rw [←zero,zero_pow (by decide)]
    positivity
  have q : (jetEn 2 f)^2 ≤ B*jetEn 3 f := (jet_interpolation sm per 1).trans
    (mul_le_mul_of_nonneg_right he hj)
  have a := pow_le_pow_left₀ (sq_nonneg _) q 2
  have b := mul_le_mul_of_nonneg_left (jet_interpolation sm per 2) (sq_nonneg B)
  norm_num only [Nat.reduceAdd] at b
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [a,b]

theorem fourth_dominates {Y D B : ℝ} (hb : 1≤B) (hy : 1024*B^7 ≤ Y)
    (h : Y^3 ≤ B^2 * D) : 256*B^5*(1+Y)^2 ≤ D := by
  have bp : 0<B := by linarith
  have l : 1≤B^7 := one_le_pow₀ hb
  have yp : 1≤Y := by linarith
  have a := pow_le_pow_left₀ (by linarith : 0≤1+Y) (by linarith : 1+Y≤2*Y) 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2)
  linarith only [mul_le_mul_of_nonneg_left a (show 0≤256*B^7 by positivity),
    mul_le_mul_of_nonneg_right hy (sq_nonneg Y), h]

theorem second_energy_rate_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    2*(∫ x in (0:ℝ)..period, phaseRate f x * iteratedDeriv 4 f x) ≤
    (∫ x in (0:ℝ)..period, (phaseNonlin f x)^2) - jetEn 4 f := by
  have c := phaseNonlin_cont sm
  have v := smooth_jet sm 4
  unfold jetEn
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (f:=fun x => (phaseNonlin f x)^2) (g:=fun x => (iteratedDeriv 4 f x)^2)
    ((c.pow 2).intervalIntegrable ..) ((v.pow 2).intervalIntegrable ..)]
  simp_rw [phaseRate_split]
  apply intervalIntegral.integral_mono_on period_pos.le
    ((((v.neg.add c).mul v).const_mul 2).intervalIntegrable ..)
    (((c.pow 2).sub (v.pow 2)).intervalIntegrable ..)
  intro x _
  simp only [Pi.sub_apply,Pi.pow_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
  nlinarith only [sq_nonneg (phaseNonlin f x - iteratedDeriv 4 f x)]

/-- Once the first derivative is controlled there is a uniform threshold
for the second energy, independent of native duration and all higher jets. -/
theorem PhasePath.second_bound {h : ℝ} {θ : ℝ → ℝ → ℝ} (p : PhasePath h θ)
    {B : ℝ} (hb : 1≤B) (he : ∀ t ∈ Icc 0 h, jetEn 1 (θ t) ≤ B)
    {t : ℝ} (ht : t∈Icc 0 h) :
    jetEn 2 (θ t) ≤ max (jetEn 2 (θ 0)) (1024*B^7) := by
  apply control_above ht.1 (p.en_cont 2) (le_max_left ..)
  intro x hx large
  have ix : x ∈ Ioo 0 h := ⟨hx.1,hx.2.trans_le ht.2⟩
  have first := he x (Ioo_subset_Icc_self ix)
  have low := coercive_fourth (p.smooth x) (p.periodic x) first
  have bound := fourth_dominates hb ((le_max_right _ _).trans large.le) low
  have en := nonlinear_energy (p.smooth x) (p.periodic x) hb first
  exact ⟨_,(second_energy_rate_bound (p.smooth x)).trans
    (sub_nonpos.mpr (en.trans bound)),p.second_rate ix⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.second_bound
