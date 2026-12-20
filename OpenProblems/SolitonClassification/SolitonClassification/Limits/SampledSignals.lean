import SolitonClassification.Limits.ComplexWaves

/-! # Locally uniform approximation of a moving phase profile suffices -/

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

def Represents (l : Filter ι) (θ : ι → ℝ → ℝ) (v : ι → ℝ → ℂ) (F : ℝ → Signal) :=
  ∀ x, Tendsto (fun p => v p.1 p.2-value (F x) (θ p.1 p.2)) (l ×ˢ 𝓝 x) (𝓝 0)

theorem Represents.parts {v : ι → ℝ → ℂ} {F : ℝ → Signal}
    (b : Represents l θ v F) (L : ℂ →L[ℝ] ℝ) :
    Tracks l θ (fun n t => L (v n t)) (fun t => project L (F t)) := by
  intro x
  have j := (L.continuous.tendsto 0).comp (b x)
  simp only [Function.comp_def,map_zero,map_sub] at j
  exact j

theorem value_close {α : Type} {g : Filter α} {a : α → Signal} {F : Signal}
    (i : Tendsto a g (𝓝 F)) (b : α → ℝ) :
    Tendsto (fun p => value (a p) (b p)-value F (b p)) g (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p =>
    (a p-F).norm_coe_le_norm (b p : AddCircle cycle))
    (tendsto_iff_norm_sub_tendsto_zero.mp i)

theorem represents {f : ι → ℝ → Signal} {F : ℝ → Signal}
    (a : ∀ x, Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (F x))) :
    Represents l θ (fun n y => value (f n y) (θ n y)) F :=
  fun x => value_close (a x) _

theorem signal_limit {f : ι → ℂ} {a : ℂ} (i : Tendsto (fun n => (f n).re) l (𝓝 a.re))
    (j : Tendsto (fun n => (f n).im) l (𝓝 a.im)) : Tendsto f l (𝓝 a) := by
  simpa only [Complex.re_add_im] using i.ofReal.add (j.ofReal.mul_const Complex.I)

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Represents.parts
#print axioms ClosedSimilarity.Limits.Selected.Averaging.value_close
#print axioms ClosedSimilarity.Limits.Selected.Averaging.represents
#print axioms ClosedSimilarity.Limits.Selected.Averaging.signal_limit
