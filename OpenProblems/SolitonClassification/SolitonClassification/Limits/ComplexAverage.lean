import SolitonClassification.Limits.SampledSignals

/-! # Averaging a complex integral with no regularity loss at short periods -/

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

theorem Rapid.complex (a : Rapid l θ)
    {v : ι → ℝ → ℂ} {F : ℝ → Signal}
    (d : ∀ n, Continuous (v n)) (b : Represents l θ v F) (c : Continuous F)
    {α β : ι → ℝ} {s t : ℝ} (i : Tendsto α l (𝓝 s)) (j : Tendsto β l (𝓝 t)) :
    Tendsto (fun n => ∫ y in α n..β n, v n y) l (𝓝 (∫ y in s..t, mean (F y))) := by
  have h (L : ℂ →L[ℝ] ℝ) (k : ∀ f, L (mean f)=avg (project L f)) :
      Tendsto (fun n => L (∫ y in α n..β n, v n y)) l
        (𝓝 (L (∫ y in s..t, mean (F y)))) := by
    rw [←L.intervalIntegral_comp_comm (f:=fun t => mean (F t)) ((mean_c.comp c).intervalIntegrable s t)]
    simp_rw [k]
    have z := a.average (fun n => L.continuous.comp (d n)) (b.parts L)
      (avg.continuous.comp ((project L).continuous.comp c)) i j
    exact z.congr fun n => L.intervalIntegral_comp_comm ((d n).intervalIntegrable _ _)
  exact signal_limit (h Complex.reCLM re_mean) (h Complex.imCLM im_mean)

theorem Rapid.integrate (a : Rapid l θ) {f : ι → ℝ → Signal} {F : ℝ → Signal}
    (e : ∀ n, Continuous (θ n)) (d : ∀ n, Continuous (f n))
    (h : ∀ x, Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (F x))) (c : Continuous F)
    {α β : ι → ℝ} {s t : ℝ} (i : Tendsto α l (𝓝 s)) (j : Tendsto β l (𝓝 t)) :
    Tendsto (fun n => ∫ y in α n..β n, value (f n y) (θ n y)) l
      (𝓝 (∫ y in s..t, mean (F y))) :=
  a.complex (fun n => (d n).eval ((AddCircle.continuous_mk' cycle).comp (e n)))
    (represents h) c i j

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.complex
#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.integrate
