import SolitonClassification.MomentJets

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable {m : Marked} {T : ℝ}

theorem Small.accel_bound (h : m.Small T) (s : ℝ) (i : Slot) :
    |m.accel s i| ≤ jetCap T := by
  have p := zero_le_one.trans h.one
  obtain ⟨a,b⟩ := m.unit_bounds s
  obtain ⟨x,y⟩ := h.tangent s
  have v := h.v s
  have k := h.k s
  cases i
  · exact h.first_bound s .tx
  · exact h.first_bound s .ty
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg]
    exact (add_le_add (by simpa using mul_le_mul v b (abs_nonneg _) p : _ ≤ T)
      (mul_le_mul k y (abs_nonneg _) p)).trans (jet_big h.one).2.1
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (by simpa using mul_le_mul v a (abs_nonneg _) p : _ ≤ T)
      (mul_le_mul k x (abs_nonneg _) p)).trans (jet_big h.one).2.1
  · exact h.first_bound s .v
  · exact h.jerk s

theorem Small.physical (h : m.Small T) (s : ℝ) (i : Slot) :
    |m.physical s i| ≤ T := by
  cases i
  · exact (position_bound h.anchor s).1.trans h.period
  · exact (position_bound h.anchor s).2.trans h.period
  · exact (m.unit_bounds s).1.trans h.one
  · exact (m.unit_bounds s).2.trans h.one
  · exact h.k s
  · exact h.v s

theorem Small.data_bound (h : m.Small T) (i : Label) :
    |m.data i| ≤ jetCap T := by
  have t := (jet_big h.one).1
  cases i
  · simpa only [data,abs_of_pos m.curve.period_pos] using h.period.trans t
  · simpa only [data,h.anchor.scale,abs_one] using h.one.trans t
  · exact h.rot.trans t
  · change |m.vx|≤jetCap T
    rw [←h.anchor.drift.1]
    exact (h.along 0).trans t
  · change |m.vy|≤jetCap T
    rw [←h.anchor.drift.2]
    have d := (jet_big h.one).2.2.1
    have p := zero_le_one.trans h.one
    exact (h.across 0).trans (by linarith only [d,pow_nonneg p 3])

theorem travel_rate (m : Marked) (t : ℝ) (i : Slot) :
    rhs m.data (m.travel t) i = m.first (t*m.curve.period) i * m.curve.period := by
  have a : HasDerivAt (fun t : ℝ => t*m.curve.period) m.curve.period t := by
    simpa using (hasDerivAt_id' t).mul_const m.curve.period
  exact (m.loop.law i t).unique ((m.first_derivative i _).comp t a)

theorem rate_change (m : Marked) (i : Slot) (s : ℝ) :
    HasDerivAt (fun r => rhs m.data (m.travel r) i)
      (m.accel (s*m.curve.period) i*m.curve.period*m.curve.period) s := by
  have a : HasDerivAt (fun t : ℝ => t*m.curve.period) m.curve.period s := by
    simpa using (hasDerivAt_id' s).mul_const m.curve.period
  simp only [m.travel_rate]
  exact ((m.second_derivative i _).comp s a).mul_const _

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.Small.accel_bound
#print axioms ClosedSimilarity.ShapeMoments.Marked.Small.data_bound
#print axioms ClosedSimilarity.ShapeMoments.Marked.travel_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.rate_change
