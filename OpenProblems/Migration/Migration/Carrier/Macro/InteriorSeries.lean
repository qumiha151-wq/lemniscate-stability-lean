import Migration.Carrier.Macro.SmoothingAdjoint

/-! # Termwise time differentiation restricted to the open strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

theorem interior_series {a b : ℝ} {I E : Type*} [Countable I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F G : I → ℝ → E} {f g : ℝ → E} {B : I → ℝ}
    (s : ∀ x, HasSum (fun i => F i x) (f x)) (t : ∀ x, HasSum (fun i => G i x) (g x))
    (d : ∀ i x, x ∈ Ioo a b → HasDerivAt (F i) (G i x) x) (c : ∀ i, Continuous (G i))
    (q : ∀ i x, ‖G i x‖ ≤ B i) (u : Summable B) (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt f (g x) x := by
  have m : Continuous g := by
    rw [show g = fun x => ∑' i, G i x from funext fun x => (t x).tsum_eq.symm]
    exact continuous_tsum c u q
  have h (y : ℝ) (hy : y ∈ Ioo a b) : (∫ x in x..y, g x) = f y - f x := by
    have j : HasSum (fun i => ∫ x in x..y, G i x) (∫ x in x..y, g x) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => B i)
        (fun i => (c i).aestronglyMeasurable)
        (fun i => Filter.Eventually.of_forall fun x _ => q i x)
        (Filter.Eventually.of_forall fun _ _ => u) intervalIntegrable_const
        (Filter.Eventually.of_forall fun z _ => t z)
    apply j.unique
    apply ((s y).sub (s x)).congr_fun
    intro i
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => d i z ((convex_Ioo a b).ordConnected.uIcc_subset hx hy hz)) ((c i).intervalIntegrable ..)
  have r := intervalIntegral.integral_hasDerivAt_right (m.intervalIntegrable x x)
    (m.stronglyMeasurableAtFilter ..) m.continuousAt
  apply (r.add_const (f x)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp only [h y hy,sub_add_cancel]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.interior_series
