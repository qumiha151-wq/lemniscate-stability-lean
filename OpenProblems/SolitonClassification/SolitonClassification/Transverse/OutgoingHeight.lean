import SolitonClassification.Transverse.TransverseProfile

/-! # Control of the transverse height on the outward leg by its endpoint alone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def outgoing (t : ℝ) := p.z.R^2*(p.z.x.path p.z.R t).im

theorem outgoing_bound (i : t ∈ Icc 0 (1:ℝ)) :
    |p.outgoing t| ≤ |p.height 0| + 2*trackCost L/p.z.R := by
  have h := (Complex.abs_im_le_norm _).trans (p.z.outward_pos i)
  have j := (Complex.abs_im_le_norm _).trans p.z.baseY
  rw [Complex.sub_im,Complex.im_ofReal_mul] at h
  rw [Complex.sub_im] at j
  have w : |(unitDir p.z.β).im| ≤ |(p.z.motion.Y 0).im|+trackCost L/p.z.R^3 := by
    have k := abs_sub_abs_le_abs_sub (unitDir p.z.β).im (p.z.motion.Y 0).im
    rw [abs_sub_comm] at k
    linarith only [j,k]
  have d := abs_sub_abs_le_abs_sub (p.z.x.path p.z.R t).im (t*(unitDir p.z.β).im)
  rw [abs_mul,abs_of_nonneg i.1] at d
  have r := p.z.pos
  rw [outgoing,height,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have x : |(p.z.x.path p.z.R t).im| ≤ |(p.z.motion.Y 0).im| + 2*(trackCost L/p.z.R^3) := by
    linarith only [w,h,d,mul_le_of_le_one_left (abs_nonneg (unitDir p.z.β).im) i.2]
  exact (mul_le_mul_of_nonneg_left x (sq_nonneg _)).trans_eq
    (by rw [mul_add]; change _ + _ = p.z.R^2*|(p.z.motion.Y 0).im|+_;field_simp)

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem outward_profile {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a)) :
    TendstoUniformlyOn (fun n => (f.p n).outgoing) (fun _ => 0) atTop (Icc 0 1) := by
  have u := (f.edge_height o).abs.add (f.scale.const_div_atTop (2*trackCost L))
  rw [abs_zero,zero_add] at u
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  filter_upwards [u.eventually (gt_mem_nhds e)] with n h
  intro t i
  rw [dist_zero_left,Real.norm_eq_abs]
  exact ((f.p n).outgoing_bound i).trans_lt h

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.outward_profile
