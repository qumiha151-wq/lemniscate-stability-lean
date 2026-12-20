import SolitonClassification.Limits.FrozenAverage

/-! # Pass to arbitrary converging endpoints for primitives or definite integrals -/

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

theorem Rapid.increments (a : Rapid l θ)
    {f v : ι → ℝ → ℝ} {F : ℝ → Wave} {G : ℝ → ℝ}
    (d : ∀ n y, HasDerivAt (f n) (v n y) y) (b : Tracks l θ v F)
    (u : ∀ y, HasDerivAt G (avg (F y)) y) (c : Continuous (fun y => avg (F y)))
    {α β : ι → ℝ} {s t : ℝ} (i : Tendsto α l (𝓝 s)) (j : Tendsto β l (𝓝 t)) :
    Tendsto (fun n => f n (β n)-f n (α n)) l (𝓝 (G t-G s)) := by
  have k := continuous_iff_continuousAt.mpr fun x => (u x).continuousAt
  have e := (varying (a.flat d b u c) i j).add
    (((k.tendsto _).comp j).sub ((k.tendsto _).comp i))
  rw [zero_add] at e
  exact e.congr fun n => by simp only [Function.comp_apply,Pi.sub_apply];ring

theorem Rapid.average (a : Rapid l θ) {v : ι → ℝ → ℝ} {F : ℝ → Wave}
    (d : ∀ n, Continuous (v n)) (b : Tracks l θ v F)
    (c : Continuous (fun y => avg (F y)))
    {α β : ι → ℝ} {s t : ℝ} (i : Tendsto α l (𝓝 s)) (j : Tendsto β l (𝓝 t)) :
    Tendsto (fun n => ∫ y in α n..β n, v n y) l (𝓝 (∫ y in s..t, avg (F y))) := by
  have h := a.increments (fun n => cumulative_d (d n)) b (cumulative_d c) c i j
  have e (g : ℝ → ℝ) (r : Continuous g) (x y : ℝ) :
      cumulative g y-cumulative g x=∫ u in x..y, g u := by
    rw [cumulative,cumulative,←intervalIntegral.integral_add_adjacent_intervals
      (r.intervalIntegrable 0 x) (r.intervalIntegrable x y),add_sub_cancel_left]
  simp_rw [e _ c] at h
  exact h.congr fun n => e _ (d n) _ _

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.increments
#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.average
