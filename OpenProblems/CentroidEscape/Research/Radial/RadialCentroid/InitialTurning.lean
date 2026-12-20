import RadialCentroid.DistinctImages

/-! # An explicit continuous angle lift for the actual initial immersion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

def oneTurn (P : ℝ) (x : ℝ → Plane) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s, θ (s+P) = θ s + 2*π) ∧
    ∀ s, HasDerivAt (fun u => complexPoint (x u)) (unitDir (θ s)) s

theorem turning : oneTurn p.length (solution p 0) := by
  refine ⟨fun s => -(π/2)+p.z.x.θ s, continuous_const.add
    (continuous_iff_continuousAt.mpr fun s => (p.z.x.turn s).continuousAt),?_,?_⟩
  · intro s
    simp only [(p.support_periods s).2.2,add_assoc]
  intro s
  have h : unitDir (-(π/2)+p.z.x.θ s) = -Complex.I * p.z.x.T s := by
    unfold Shot.T unitDir
    push_cast
    rw [add_mul, Complex.exp_add, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
  simp_rw [turn_eq,h]
  exact (p.z.x.dX s).const_mul _

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.turning
