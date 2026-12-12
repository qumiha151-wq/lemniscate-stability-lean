import LengthGrowth.ActualFlow.ChordSym
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Identify the two ends of a closed interval and pull back the resulting
continuous function from the circle. Both endpoints are retained. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem loop_extension_on {X : Type*} [TopologicalSpace X] {T : ℝ} (hT : 0 < T)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T)) (he : f 0 = f T) :
    ∃ g : ℝ → X, Continuous g ∧ Function.Periodic g T ∧ EqOn g f (Icc 0 T) := by
  let : Fact (0 < T) := ⟨hT⟩
  let g (x : ℝ) := AddCircle.liftIco T 0 f (x : AddCircle T)
  have hp : Function.Periodic g T := by
    intro x
    simp only [g,AddCircle.coe_add_period]
  refine ⟨g,(AddCircle.liftIco_zero_continuous he hf).comp (AddCircle.continuous_mk' T),
    hp,?_⟩
  intro x hx
  rcases hx.2.lt_or_eq with lt|rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1,lt⟩
  · have h₀ : g 0 = f 0 := AddCircle.liftIco_zero_coe_apply ⟨le_rfl,hT⟩
    simpa only [zero_add] using (hp 0).trans (h₀.trans he)

theorem loop_extension {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (he : f 0 = f T) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g T ∧ EqOn g f (Icc 0 T) :=
  loop_extension_on hT hf he

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_extension
