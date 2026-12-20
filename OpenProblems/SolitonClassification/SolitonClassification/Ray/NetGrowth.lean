import SolitonClassification.Ray.ScaledObservation

/-! # A positive gain in the negative projection over one physical interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- All parameters vary, including the local inverse time r. -/
def Gain (α c : ℝ) :=
  ∀ (x : Shot) (N s r : ℝ), Step x N s r c → 1 ≤ N*r →
    (α < |x.k s/r| ∨ α < |x.v s/r^2|) →
    x.drop s + 2*c*N^2*(1/r) ≤ x.drop (s+1/r)

theorem gain_exists {α : ℝ} (a : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ c ≤ α ∧ Gain α c := by
  obtain ⟨η,y,d⟩ := observation a
  let c := min α (η/3)
  have n : 0 < c := lt_min a (by positivity)
  have j : 3*c ≤ η := by linarith only [show c ≤ η/3 from min_le_right _ _]
  refine ⟨c,n,min_le_left _ _,?_⟩
  intro x N s r z w start
  have g := d _ _ _ _ _ (z.swing w) z.potential
    (by simpa [Step.K,Step.V,sample] using start)
  simp only [Step.pot,sample,zero_div,add_zero,mul_zero,mul_one] at g
  have h := j.trans g
  have m := z.pos
  have u := z.zone.size
  field_simp at h ⊢
  linarith only [h]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.gain_exists
