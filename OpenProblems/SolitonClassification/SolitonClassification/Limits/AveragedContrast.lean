import SolitonClassification.Limits.AmplifiedObservable

/-! # The same clock averages normalized differences even at vanishing separation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι : Type} {l : Filter ι} {θ : ι → ℝ → ℝ}

theorem Rapid.contrast {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Rapid l θ) {f : E → Signal} {D : ℝ → E →L[ℝ] Signal}
    {u v : ι → ℝ → E} {z d : ℝ → E} {k : ι → ℝ}
    (m : ∀ x, HasStrictFDerivAt f (D x) (z x))
    (b : ∀ x, Tendsto (fun p => u p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (z x)))
    (c : ∀ x, Tendsto (fun p => v p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (z x)))
    (w : ∀ x, Tendsto (fun p => k p.1 • (u p.1 p.2-v p.1 p.2)) (l ×ˢ 𝓝 x) (𝓝 (d x)))
    (e : ∀ n, Continuous (θ n))
    (g : ∀ n, Continuous (fun t => f (u n t))) (h : ∀ n, Continuous (fun t => f (v n t)))
    (r : Continuous (fun x => D x (d x)))
    {α β : ι → ℝ} {s t : ℝ} (i : Tendsto α l (𝓝 s)) (j : Tendsto β l (𝓝 t)) :
    Tendsto (fun n => k n • ((∫ x in α n..β n, value (f (u n x)) (θ n x))-
      (∫ x in α n..β n, value (f (v n x)) (θ n x)))) l
      (𝓝 (∫ x in s..t, mean (D x (d x)))) := by
  have S (x : ℝ) := scaled (m x) (b x) (c x) (w x)
  refine (a.integrate (f:=fun n t => k n • (f (u n t)-f (v n t))) e
    (fun n => ((g n).sub (h n)).const_smul (k n)) S r i j).congr fun n => ?_
  have y := (AddCircle.continuous_mk' cycle).comp (e n)
  erw [←intervalIntegral.integral_sub (((g n).eval y).intervalIntegrable _ _)
      (((h n).eval y).intervalIntegrable _ _),←intervalIntegral.integral_smul]
  rfl

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.contrast
