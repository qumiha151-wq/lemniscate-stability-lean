import SolitonClassification.Transverse.OutgoingHeight

/-! # Matching a microscopic limiting solution without exchanging the two limits -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem slow_inner (x : ℝ) : Tendsto (fun n => (f.p n).innerTime x) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp f.scale).const_div_atTop x

theorem offset_limit {J : ℝ → ℝ} {a : ℝ}
    (p : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n => (f.p n).scaledCross ((f.p n).innerTime x)) atTop (𝓝 (J x)))
    (g : Tendsto J atTop (𝓝 a)) :
    Tendsto (fun n => (f.p n).offset) atTop (𝓝 a) := by
  obtain ⟨C,h⟩ := uniform_cost
  have l : Tendsto (fun x : ℝ => 1+x) atTop atTop := tendsto_atTop_mono
    (fun x => le_add_of_nonneg_left zero_le_one) tendsto_id
  have r := (l.const_div_atTop (crossCost c C)).add
    (tendsto_iff_dist_tendsto_zero.mp g)
  rw [zero_add] at r
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have b : 0 < ε/2 := by positivity
  obtain ⟨x,w,y⟩ := ((eventually_ge_atTop 0).and (r.eventually (gt_mem_nhds b))).exists
  filter_upwards [f.floors,(f.slow_inner x).eventually (gt_mem_nhds left_pos),
    Metric.tendsto_nhds.mp (p x w) _ b] with n k u z
  have j := (f.p n).matching h k w (u.le.trans (f.p n).times.1) (f.p n).times.2
  have m := (dist_triangle (f.p n).offset ((f.p n).scaledCross ((f.p n).innerTime x)) a).trans
    (add_le_add (show dist _ _ ≤ crossCost c C/(1+x) from Real.dist_eq .. ▸ j)
      (dist_triangle _ (J x) _))
  apply m.trans_lt
  change crossCost c C/(1+x)+dist (J x) a < ε/2 at y
  linarith only [y,z]

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.offset_limit
