import RadialCentroid.ArclengthWeights

/-! # Averaging the transverse limits on a fixed interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

theorem average_limit {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (u : TendstoUniformlyOn a b atTop (Icc 0 1))
    (ha : ∀ n, Continuous (a n)) (hb : Continuous b) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, a n x) atTop (𝓝 (∫ x in (0:ℝ)..1, b x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u (ε/2) (by positivity)] with n h
  rw [dist_eq_norm,← intervalIntegral.integral_sub
    ((ha n).intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans_lt
  · simp only [sub_zero,abs_one,mul_one]
    linarith
  intro x hx
  rw [← dist_eq_norm,dist_comm]
  rw [uIoc_of_le zero_le_one] at hx
  exact (h x ⟨hx.1.le,hx.2⟩).le

def limitCurve := Series.shape (incomingConstant/√2)

theorem limitCurve_cont : Continuous limitCurve := by
  unfold limitCurve Series.shape density waveHeight
  fun_prop

theorem mean_raw :
    Tendsto (fun n => halfMean (f.p n)/(f.p n).z.R) atTop
      (𝓝 ((center * (∫ u in (0:ℝ)..1, limitCurve u)) / (1+center))) := by
  have g := γ_pos
  have h := average_limit f.whole_profile.1 (fun n => outgoing_cont (f.p n)) continuous_const
  have v := average_limit f.whole_profile.2 (fun n => return_cont (f.p n)) limitCurve_cont
  have w := (h.add (f.terminal.mul v)).div (tendsto_const_nhds (x:=(1:ℝ)) |>.add f.terminal)
    (by unfold center; positivity)
  simp only [intervalIntegral.integral_zero, zero_add] at w
  simp_rw [weighted]
  exact w

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.average_limit
#print axioms ClosedSimilarity.Limits.Ray.Centroid.mean_raw
