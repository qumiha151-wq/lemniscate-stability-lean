import SolitonClassification.Ray.BandGrowth

/-! # Fixing a transition width independently of the outgoing length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def threshold (q : ℝ) := q^2/240

structure Width (q c : ℝ) : Prop where
  pos : 0 < c
  bound : c ≤ threshold q
  small : threshold q ≤ 1/8
  gain : Gain (threshold q) c

theorem width_exists {q : ℝ} (p : 0 < q) (k : q ≤ 1/10^12) :
    ∃ c : ℝ, Width q c := by
  obtain ⟨c,y,l,g⟩ := gain_exists (show 0 < threshold q by unfold threshold; positivity)
  refine ⟨c,y,l,?_,g⟩
  unfold threshold
  linarith only [pow_le_pow_left₀ p.le k 2]

structure Large (L c R : ℝ) : Prop where
  twice : 2*L ≤ R
  track : 8*trackCost L ≤ R^3
  speed : 4 ≤ c*R^4

theorem Width.large {q c : ℝ} (w : Width q c) (L : ℝ) :
    ∀ᶠ R in atTop, Large L c R := by
  have a := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).eventually
    (eventually_ge_atTop (8*trackCost L))
  have b := (tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).eventually
    (eventually_ge_atTop (4/c))
  filter_upwards [a,b,eventually_ge_atTop (2*L)] with r h k t
  exact ⟨t,h,by rw [mul_comm]; exact (div_le_iff₀ w.pos).mp k⟩

theorem Mark.drop_start {L R q : ℝ} {x : Shot} (z : Mark x L R q) :
    8*threshold q*R^5 ≤ x.drop (R^3) := by
  have r : 0 < R := by linarith [z.start,z.order]
  have y := z.projection z.tip
  have f : (x.jet R).entry * R^5 = x.drop (R^3) := by
    unfold Jet.entry Shot.jet Shot.drop
    dsimp
    field_simp
    ring
  rw [← f]
  exact mul_le_mul_of_nonneg_right (by unfold threshold; linarith only [y]) (by positivity)

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.width_exists
#print axioms ClosedSimilarity.Limits.Ray.Width.large
#print axioms ClosedSimilarity.Limits.Ray.Mark.drop_start
