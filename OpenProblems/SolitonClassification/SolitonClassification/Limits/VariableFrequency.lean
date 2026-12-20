import SolitonClassification.Limits.AveragedContrast

/-! # Admissible clocks allow a slowly varying nonzero speed and bounded phase drift -/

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

theorem of_ratio {ε : ι → ℝ} {v : ι → ℝ → ℝ} {s : ℝ → ℝ}
    (h : Tendsto ε l (𝓝 0)) (u : ∀ x, s x≠0)
    (d : ∀ n t, HasDerivAt (θ n) (v n t) t)
    (c : ∀ x, Tendsto (fun p => ε p.1*v p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (s x))) :
    Rapid l θ := by
  intro x
  refine ⟨fun n => ε n/s x,fun p => v p.1 p.2,by simpa using h.div_const (s x),
    Eventually.of_forall fun _ => d _ _,?_⟩
  have k := (c x).div_const (s x)
  rw [div_self (u x)] at k
  exact k.congr fun _ => by rw [div_mul_eq_mul_div]

theorem shifted_sample {α : Type} {g : Filter α} {a : α → Wave} {F : Wave}
    {ε : α → ℝ} (h : Tendsto ε g (𝓝 0)) (i : Tendsto a g (𝓝 F)) (b : α → ℝ) :
    Tendsto (fun p => ε p*atPhase (a p) (b p)) g (𝓝 0) := by
  have j := (h.mul (sample_close i b)).add (small_sample h b F)
  rw [zero_mul,zero_add] at j
  exact j.congr fun _ => by ring

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.of_ratio
#print axioms ClosedSimilarity.Limits.Selected.Averaging.shifted_sample
