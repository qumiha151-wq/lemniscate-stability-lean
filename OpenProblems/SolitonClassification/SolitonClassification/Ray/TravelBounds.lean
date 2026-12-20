import SolitonClassification.Ray.OriginStress
import SolitonClassification.Ray.CentreReturn

/-! # Position and stress along the entire outward trip on the diameter scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem outward_pos {t : ℝ} (i : t ∈ Icc (0:ℝ) 1) :
    ‖z.x.path z.R t - (t:ℂ)*unitDir z.β‖ ≤ trackCost L/z.R^3 := by
  have a := z.passage.mark.tracking z.passage.large.twice z.passage.initial _ (time_mem z.pos i)
  have j : z.x.path z.R t - (t:ℂ)*unitDir z.β =
      (z.x.X (z.R^3*t) - ((z.R^3*t:ℝ):ℂ)*unitDir z.β)/(z.R:ℂ)^3 := by
    unfold Shot.path
    push_cast
    have := z.nc
    field_simp
  rw [j,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.pos]
  exact div_le_div_of_nonneg_right a (pow_nonneg z.pos.le _)

theorem outward_force (d : initialCost L ≤ z.R) {t : ℝ} (i : t ∈ Icc (0:ℝ) 1) :
    ‖z.x.force z.R t‖ ≤ 2/z.R^4 := by
  have p := z.pos
  rw [Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.pos]
  refine (div_le_div_of_nonneg_right (z.outward_stress d (time_mem p i))
    (show 0 ≤ z.R^6 by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end Run

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem outbound :
    TendstoUniformlyOn (fun i => (f.p i).z.x.path (f.p i).z.R) (fun t : ℝ => (t:ℂ)) atTop
      (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => (f.p i).z.x.force (f.p i).z.R) (fun _ => 0) atTop
      (Icc 0 1) := by
  have a := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp f.scale).const_div_atTop (trackCost L)
  have d := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp f.scale).const_div_atTop 2
  have c : Tendsto (fun i => trackCost L/(f.p i).z.R^3 + |(f.p i).z.β|) atTop (𝓝 0) := by
    simpa using a.add f.bearing.abs
  constructor <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro ε e
  · filter_upwards [c.eventually (gt_mem_nhds e)] with i k
    intro y j
    rw [dist_comm,dist_eq_norm]
    refine lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _
      ((y:ℂ)*unitDir (f.p i).z.β) _).trans (add_le_add ((f.p i).z.outward_pos j) ?_)) k
    nth_rw 2 [← mul_one (y:ℂ)]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) j.2).trans
    simpa only [show unitDir 0 = 1 from spin_zero,sub_zero] using unit_dist (f.p i).z.β 0
  · filter_upwards [d.eventually (gt_mem_nhds e),f.scale.eventually
      (eventually_ge_atTop (initialCost L))] with i k t
    intro y j
    rw [dist_zero_left]
    exact ((f.p i).z.outward_force t j).trans_lt k

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.outbound
