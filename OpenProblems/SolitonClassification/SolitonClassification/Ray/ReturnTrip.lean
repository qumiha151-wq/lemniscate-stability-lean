import SolitonClassification.Ray.EndpointZero

/-! # Matched radial trajectories for every sufficiently large integer -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Trip (L q c : ℝ) where
  z : Run L q c
  n : ℕ
  t : ℝ
  times : t ∈ Icc leftTime rightTime
  clear : z.Clear rightTime
  range : z.phaseScale t ∈ Ioo lowerMass upperMass
  angle : z.heading t = π
  cycle_eq : z.phase t = crest + n*cycle
  horizontal : (z.motion.Y t).re = 0
namespace Rect

variable {L a m q c δ H : ℝ} {n : ℕ} (r : Rect L a m q c δ H n)

include r in
theorem matched : ∃ x : Trip L q c, x.n = n := by
  obtain ⟨y,u⟩ := r.solve
  have i := r.time y
  have p := r.ready y
  have e : π-(r.run y).heading (y.val 3) = 0 := u 1 (by decide)
  have f : (r.run y).phase (y.val 3)-crest-n*cycle = 0 := u 2 (by decide)
  have g : -((r.run y).motion.Y (y.val 3)).re = 0 := u 3 (by decide)
  exact ⟨⟨r.run y,n,y.val 3,i,p.exactPhase,p.clock _ i,(sub_eq_zero.mp e).symm,
    by linarith only [f],neg_eq_zero.mp g⟩,rfl⟩

end Rect

theorem trips {q : ℝ} (p : 0 < q) (s : q ≤ 1/10^13) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ x : Trip 1000 q c, x.n = n := by
  obtain ⟨a,m,b⟩ := prepare (L := 1000) le_rfl p (by linarith only [s]) (by linarith only [s])
  obtain ⟨c,δ,H,d⟩ := b.design
  refine ⟨c,d.width,?_⟩
  filter_upwards [d.rectangles] with n i
  exact i.some.matched

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Rect.matched
#print axioms ClosedSimilarity.Limits.Ray.trips
