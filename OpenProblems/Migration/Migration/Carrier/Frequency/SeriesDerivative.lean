import Migration.Carrier.Frequency.MatrixBasis

/-! # Differentiate a series with a common summable bound on its first derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

theorem series_derivative {I E : Type*} [Countable I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F G : I → ℝ → E} {f g : ℝ → E} {B : I → ℝ}
    (s : ∀ x, HasSum (fun i => F i x) (f x)) (t : ∀ x, HasSum (fun i => G i x) (g x))
    (d : ∀ i x, HasDerivAt (F i) (G i x) x) (c : ∀ i, Continuous (G i))
    (b : ∀ i x, ‖G i x‖ ≤ B i) (u : Summable B) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have a : Continuous g := by
    rw [show g = fun x => ∑' i, G i x from funext fun x => (t x).tsum_eq.symm]
    exact continuous_tsum c u b
  have h (y : ℝ) : (∫ x in (0:ℝ)..y, g x) = f y - f 0 := by
    have j : HasSum (fun i => ∫ x in (0:ℝ)..y, G i x) (∫ x in (0:ℝ)..y, g x) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => B i)
        (fun i => (c i).aestronglyMeasurable)
        (fun i => Filter.Eventually.of_forall fun x _ => b i x)
        (Filter.Eventually.of_forall fun _ _ => u) intervalIntegrable_const
        (Filter.Eventually.of_forall fun z _ => t z)
    apply j.unique
    apply ((s y).sub (s 0)).congr_fun
    intro i
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => d i z) ((c i).intervalIntegrable ..)
  have r := intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable 0 x)
    (a.stronglyMeasurableAtFilter ..) a.continuousAt
  apply (r.add_const (f 0)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => by simp only [h,sub_add_cancel]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.series_derivative
