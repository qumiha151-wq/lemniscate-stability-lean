import SolitonClassification.Transverse.StableProjection

/-! # A fixed positive slow time reads the same transverse area as the moving terminal point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def offset := p.scaledCross p.t

theorem early (t : ℝ) (j : t ∈ Icc 0 p.t) : t ∈ Icc 0 rightTime :=
  ⟨j.1,j.2.trans p.times.2⟩

theorem cross_gap {C t : ℝ} (a : UniformCost C) (k : p.Floor) (j : t ∈ Icc 0 p.t) :
    |p.offset-p.scaledCross t| ≤ crossCost c C / (p.z.R^4*(p.layer+t)) := by
  have h := p.z.pos
  have u := p.cross_span a k j.1 j.2 p.times.2
  have y := add_pos_of_pos_of_nonneg p.layer_pos j.1
  rw [offset,scaledCross,scaledCross,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [show p.flow.h=p.z.R^6 from rfl] at u
  field_simp at u ⊢
  exact u

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)
variable {u : ℕ → ℝ} {b : ℝ}

theorem layer_zero : Tendsto (fun n => (f.p n).layer) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp f.scale).const_div_atTop 1

theorem at_positive {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a))
    (i : ∀ n, u n ∈ Icc 0 (f.p n).t) (g : Tendsto u atTop (𝓝 b)) (l : 0 < b) :
    Tendsto (fun n => (f.p n).scaledCross (u n)) atTop (𝓝 a) := by
  obtain ⟨C,j⟩ := uniform_cost
  have k := f.layer_zero.add g
  rw [zero_add] at k
  apply tendsto_of_tendsto_of_dist o
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    ((((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp f.scale).atTop_mul_pos l k).const_div_atTop (crossCost c C))
  filter_upwards [f.floors] with n h
  rw [Real.dist_eq]
  exact (f.p n).cross_gap j h (i n)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.at_positive
