import RadialCentroid.ReflectionMean

/-! # Exact weights of the two portions of the half period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

theorem outgoing_eq (u : ℝ) :
    p.outgoing u = ordinate p (p.z.R^3*u) / p.z.R := by
  have h := p.z.pos
  rw [Trip.outgoing,Shot.path, ← Complex.ofReal_pow, Complex.div_ofReal_im,ordinate]
  field_simp

theorem return_eq (u : ℝ) : p.height u = p.outgoing (1+u) := by
  rw [Trip.height,Trip.outgoing,Trip.flow,Run.motionY]

theorem outgoing_cont : Continuous p.outgoing := by
  rw [funext (outgoing_eq p)]
  exact ((contY p).comp (continuous_const.mul continuous_id)).div_const _

theorem return_cont : Continuous (fun u => p.height (u*p.t)) := by
  simp_rw [return_eq]
  exact (outgoing_cont p).comp (continuous_const.add (continuous_id.mul continuous_const))

theorem weighted :
    halfMean p / p.z.R = ((∫ u in (0:ℝ)..1, p.outgoing u) +
      p.t * (∫ u in (0:ℝ)..1, p.height (u*p.t))) / (1 + p.t) := by
  have pt : 0 < p.t := left_pos.trans_le p.times.1
  have h := p.z.pos
  have v : p.t * (∫ u in (0:ℝ)..1, p.height (u*p.t)) =
      ∫ u in (1:ℝ)..1+p.t, p.outgoing u := by
    rw [intervalIntegral.integral_comp_mul_right p.height pt.ne',zero_mul,one_mul,
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ pt.ne',one_mul]
    simp_rw [return_eq]
    rw [intervalIntegral.integral_comp_add_left,add_zero]
  rw [v,intervalIntegral.integral_add_adjacent_intervals
    ((outgoing_cont p).intervalIntegrable _ _) ((outgoing_cont p).intervalIntegrable _ _)]
  simp_rw [outgoing_eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
    (ordinate p) (pow_ne_zero 3 h.ne'),mul_zero,smul_eq_mul]
  unfold halfMean Trip.half Run.time
  field_simp

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.weighted
