import Migration.ContinuationStressDiff
import Migration.ContinuationHorizon

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 800000

/-- A bound in the same two-jet distance as for the centered primitive,
with the averaging factor retained. -/
theorem mean_stress_lipschitz {B D : ℝ} (hb : 1 ≤ B) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (hd : jetEn 1 (f-g)+jetEn 2 (f-g) ≤ D) :
    |average (stress f) - average (stress g)| ≤ Real.sqrt (4*B^3*D)/period := by
  have bp : 0 < B := zero_lt_one.trans_le hb
  let M := ∫ x in (0:ℝ)..period, |stress f x - stress g x|
  have hm : 0 ≤ M :=
    intervalIntegral.integral_nonneg period_pos.le (fun _ _ => abs_nonneg _)
  have q := stress_diff_young hb sf pf sg pg hf hg (M/(2*B^2)) (by positivity)
  change M/(2*B^2)*M ≤ _ at q
  field_simp at q
  have bound : M^2 ≤ 4*B^3*D := by
    linarith only [q,mul_le_mul_of_nonneg_left hd (show 0 ≤ B^3 by positivity)]
  have cf := continuous_stress (sf.of_le (by decide))
  have cg := continuous_stress (sg.of_le (by decide))
  rw [average,average,←sub_div,←intervalIntegral.integral_sub
    (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),abs_div,abs_of_pos period_pos]
  exact div_le_div_of_nonneg_right ((intervalIntegral.abs_integral_le_integral_abs
    period_pos.le).trans (Real.le_sqrt_of_sq_le bound)) period_pos.le

/-- Compare the two metric factors at a common normalized time. -/
theorem PhasePath.log_ratio_bound {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}
    (p : PhasePath h θ) (q : PhasePath k ψ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {t B D : ℝ} (ht : 0 ≤ t) (hb : 1 ≤ B)
    (hf : ∀ u ∈ Icc 0 t, jetEn 1 (θ u) + jetEn 2 (θ u) ≤ B)
    (hg : ∀ u ∈ Icc 0 t, jetEn 1 (ψ u) + jetEn 2 (ψ u) ≤ B)
    (hd : ∀ u ∈ Icc 0 t, jetEn 1 (θ u-ψ u) + jetEn 2 (θ u-ψ u) ≤ D) :
    |Real.log (radiusFromPhase r θ t) - Real.log (radiusFromPhase s ψ t)| ≤
      |Real.log r - Real.log s| + t*Real.sqrt (4*B^3*D)/period := by
  have bd (u : ℝ) (hu : u ∈ Icc 0 t) :
      |average (stress (θ u)) - average (stress (ψ u))| ≤ Real.sqrt (4*B^3*D)/period :=
    mean_stress_lipschitz hb (p.smooth u) (p.periodic u) (q.smooth u) (q.periodic u)
      (hf u hu) (hg u hu) (hd u hu)
  have est := (intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=fun u => average (stress (θ u)) - average (stress (ψ u))) ht).trans
    (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => Real.sqrt (4*B^3*D)/period)
      ht ((p.mean_cont.sub q.mean_cont).abs.intervalIntegrable ..) intervalIntegrable_const bd)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,←mul_div_assoc,
    intervalIntegral.integral_sub (p.mean_cont.intervalIntegrable ..)
      (q.mean_cont.intervalIntegrable ..)] at est
  rw [radiusFromPhase,radiusFromPhase,Real.log_mul hr.ne' (Real.exp_pos _).ne',
    Real.log_mul hs.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    show ∀ a b c d : ℝ, a + -b - (c + -d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub ..).trans (add_le_add_right est _)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.log_ratio_bound
