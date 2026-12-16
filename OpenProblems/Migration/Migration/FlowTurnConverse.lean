import Migration.FlowTurnOrientation

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
def translating (v : ℝ) (X : ℝ → ℂ) (t a : ℝ) := (t:ℂ) + X (a-v*t)

/-- Extract the autonomous system from the unscaled PDE at a single time. -/
theorem profile_from_slice {v : ℝ} {X : ℝ → ℂ}
    (solution : Graph.Phase 0 (translating v X))
    (up : ∃ a, 0 < (deriv X a).im) :
    ∃ p : Profile, p.v = v ∧ p.X = X := by
  let W := fun z => (‖deriv X z‖ ^ 2)⁻¹ • deriv X z
  have zero : translating v X 0 = X := by funext x; simp [translating]
  have k (a : ℝ) : deriv X a ≠ 0 := by simpa only [zero] using (solution a).1
  have d (a : ℝ) : DifferentiableAt ℝ X a := by
    simpa only [zero] using (solution a).2.2.1
  have t (a : ℝ) : HasDerivAt (fun r => translating v X r a) (1-v • deriv X a) 0 := by
    have i : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 :=
      Plane.Tip.parts (hasDerivAt_id' 0) (hasDerivAt_const 0 0)
    convert i.add ((d (a-v*0)).hasDerivAt.scomp 0 (((hasDerivAt_id' 0).const_mul v).const_sub a))
      using 1 <;> try rfl
    simp [sub_eq_add_neg]
  have dw (a : ℝ) : HasDerivAt W (‖deriv X a‖^2 • (v • deriv X a - 1)) a := by
    obtain ⟨m,e⟩ := (solution a).2.2.2
    rw [zero] at m
    rw [zero,(t a).deriv] at e
    have g : v • deriv X a - 1 = (‖deriv X a‖^2)⁻¹ • deriv W a := by
      rw [← neg_sub]
      exact neg_eq_iff_eq_neg.mpr e
    rw [g,smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (k a)))]
    exact m.hasDerivAt
  obtain ⟨b,h⟩ := up
  have w (a : ℝ) : 0 < (W a).im := sign k (fun _ => rfl) dw h a
  exact ⟨⟨X,deriv X,W,v,fun a => (d a).hasDerivAt,fun a => rfl,w,dw⟩,rfl,rfl⟩

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.profile_from_slice
