import SolitonClassification.Ray.TripProfile

/-! # Primitive smooth closed pure expanders at all large oscillator indices -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem matched_expanders {q : ℝ} (p : 0 < q) (s : q ≤ 1/10^13) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ x : Trip 1000 q c,
      x.n = n ∧ ContDiff ℝ ∞ x.z.x.X ∧ (∀ t, HasDerivAt x.z.x.X (x.z.x.T t) t) ∧
      (∀ t, ‖x.z.x.T t‖ = 1) ∧ Function.Periodic x.z.x.X x.length ∧ 0 < x.length ∧
      (∀ l : ℝ, 0 < l → Function.Periodic x.z.x.X l → x.length ≤ l) ∧
      (∀ t, x.profile.c.positionForce t = -x.profile.c.normalSupport t) ∧
      x.profile.rotation = 2*π := by
  obtain ⟨c,j,g⟩ := trips p s
  refine ⟨c,j,?_⟩
  filter_upwards [g] with n i
  obtain ⟨x,h⟩ := i
  exact ⟨x,h,x.z.x.smooth,x.z.x.dX,x.z.x.norm_T,fun t => (x.closes t).2.1,x.length_pos,
    fun _ v => x.primitive v,x.law,x.rotation⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.matched_expanders
