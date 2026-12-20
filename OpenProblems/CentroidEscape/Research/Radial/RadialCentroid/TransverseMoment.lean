import RadialCentroid.AverageLimit

/-! # Evaluation of the universal transverse moment by the area of a semidisk -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

theorem return_area : center * (∫ u in (0:ℝ)..1, limitCurve u) =
    π * (-incomingConstant) / (4*omega0) := by
  have g := γ_pos
  have w := omega0_pos
  have h : √topHeight = 1/(3*omega0) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt top_pos.le,topHeight,← freq]
    field_simp
  have r : 0 < center := by unfold center; positivity
  have e (u : ℝ) : limitCurve u = 6*γ*(-incomingConstant/√2)*density (u*center) := by
    unfold limitCurve Series.shape
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right density r.ne',
    zero_mul,one_mul,smul_eq_mul,← mass,center_mass,h]
  field_simp
  ring

def meanConstant := π * (-incomingConstant) / (4*omega0*(1+center))

theorem meanConstant_pos : 0 < meanConstant := by
  have a : 0 < -incomingConstant := by linarith [incoming_bound]
  have w := omega0_pos
  have g := γ_pos
  unfold meanConstant center
  positivity

theorem mean_scaled : Tendsto (fun n => halfMean (f.p n)/(f.p n).z.R)
    atTop (𝓝 meanConstant) := by
  have h := mean_raw f
  rw [return_area,div_div] at h
  exact h

theorem unbounded : Tendsto (fun n => halfMean (f.p n)) atTop atTop := by
  have g := (mean_scaled f).pos_mul_atTop meanConstant_pos f.scale
  exact g.congr fun n => div_mul_cancel₀ _ (f.p n).z.pos.ne'

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.return_area
#print axioms ClosedSimilarity.Limits.Ray.Centroid.meanConstant_pos
#print axioms ClosedSimilarity.Limits.Ray.Centroid.mean_scaled
#print axioms ClosedSimilarity.Limits.Ray.Centroid.unbounded
