import SolitonClassification.Ray.ReflectedFrame

/-! # Two reflections close the support, the frame and the position with one full turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem length_pos : 0 < p.length := mul_pos (by norm_num) p.half_pos

theorem mirror (s : ℝ) :
    p.z.x.T (p.length-s) = conj (p.z.x.T s) ∧
    p.z.x.X (p.length-s) = -conj (p.z.x.X s) ∧
    p.z.x.S (p.length-s) = conj (p.z.x.S s) :=
  p.z.x.reflect_plane p.velocity p.axis (by rw [p.turn]; simpa using spin_full 1) s

theorem parity (s : ℝ) :
    p.z.x.T (-s) = conj (p.z.x.T s) ∧
    p.z.x.X (-s) = -conj (p.z.x.X s) ∧
    p.z.x.S (-s) = conj (p.z.x.S s) := by
  simpa only [mul_zero,zero_sub] using
    p.z.x.reflect_plane p.z.x.v0 p.z.x.G0 (by rw [p.z.x.θ0,mul_zero,spin_zero]) s

theorem closes (s : ℝ) :
    p.z.x.T (s+p.length) = p.z.x.T s ∧
    p.z.x.X (s+p.length) = p.z.x.X s ∧
    p.z.x.S (s+p.length) = p.z.x.S s := by
  have h := p.mirror (-s)
  simpa only [sub_neg_eq_add,add_comm p.length s,(p.parity s).1,(p.parity s).2.1,
    (p.parity s).2.2,starRingEnd_self_apply,map_neg,neg_neg] using h

theorem support_periods (s : ℝ) :
    p.z.x.k (s+p.length) = p.z.x.k s ∧
    p.z.x.v (s+p.length) = p.z.x.v s ∧
    p.z.x.θ (s+p.length) = p.z.x.θ s+2*π := by
  have y := p.z.x.mirror p.velocity p.axis (-s)
  have j := p.z.x.mirror p.z.x.v0 p.z.x.G0 s
  simp only [mul_zero,zero_sub,p.z.x.θ0] at j
  rw [← length,sub_neg_eq_add,add_comm p.length s] at y
  exact ⟨y.1.trans j.1,y.2.1.trans (by rw [j.2.1,neg_neg]),by
    rw [y.2.2.2.2,p.turn,j.2.2.2.2,sub_neg_eq_add,add_comm]⟩

theorem total_turn : p.z.x.θ p.length = 2*π := by
  simpa [p.z.x.θ0] using (p.support_periods 0).2.2

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.closes
#print axioms ClosedSimilarity.Limits.Ray.Trip.support_periods
#print axioms ClosedSimilarity.Limits.Ray.Trip.total_turn
