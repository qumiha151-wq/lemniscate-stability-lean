import SolitonClassification.Limits.UnfixedLimits

/-! # A rapid clock with arbitrary initial phase and varying local frequency -/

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

def Rapid (l : Filter ι) (θ : ι → ℝ → ℝ) :=
  ∀ x : ℝ, ∃ (κ : ι → ℝ) (v : ι × ℝ → ℝ), Tendsto κ l (𝓝 0) ∧
    (∀ᶠ p in l ×ˢ 𝓝 x, HasDerivAt (θ p.1) (v p) p.2) ∧
    Tendsto (fun p => κ p.1*v p) (l ×ˢ 𝓝 x) (𝓝 1)

theorem affine {r : ι → ℝ} (a : Tendsto r l atTop) (b : ι → ℝ) :
    Rapid l (fun i t => r i*t+b i) := by
  intro x
  refine ⟨fun n => (r n)⁻¹,fun p => r p.1,tendsto_inv_atTop_zero.comp a,
    Eventually.of_forall fun p => (hasDerivAt_const_mul _).add_const _,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(a.comp (tendsto_fst (g:=𝓝 x))).eventually (eventually_gt_atTop 0)]
    with p hp
  exact (inv_mul_cancel₀ hp.ne').symm

theorem small_sample {α : Type} {g : Filter α} {a : α → ℝ}
    (i : Tendsto a g (𝓝 0)) (b : α → ℝ) (F : Wave) :
    Tendsto (fun p => a p*atPhase F (b p)) g (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have j := i.norm.mul_const ‖F‖
  rw [norm_zero,zero_mul] at j
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (at_bound _ _) (norm_nonneg _)

theorem sample_close {α : Type} {g : Filter α} {a : α → Wave} {F : Wave}
    (i : Tendsto a g (𝓝 F)) (b : α → ℝ) :
    Tendsto (fun p => atPhase (a p) (b p)-atPhase F (b p)) g (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p => at_bound (a p-F) (b p))
    (tendsto_iff_norm_sub_tendsto_zero.mp i)

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.affine
#print axioms ClosedSimilarity.Limits.Selected.Averaging.small_sample
#print axioms ClosedSimilarity.Limits.Selected.Averaging.sample_close
