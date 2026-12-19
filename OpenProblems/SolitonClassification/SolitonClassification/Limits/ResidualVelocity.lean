import SolitonClassification.Limits.DiameterChain
import SolitonClassification.Limits.VariationIntegral

/-! # Vanishing velocity almost everywhere on the simultaneous zero set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem ae_flat_fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {f : ℝ → E} (e : ∀ x∈S, f x=0) :
    ∀ᵐ x, x∈S → deriv f x=0 := by
  filter_upwards [countable_setOfPred_isolated_right_within (s:=S) |>.ae_notMem volume]
    with x hx
  intro i
  have h : (𝓝[S ∩ Ioi x] x).NeBot := ⟨fun q => hx ⟨i,q⟩⟩
  have b : ∀ᶠ y in 𝓝[S ∩ Ioi x] x, f y=0 :=
    (eventually_mem_nhdsWithin).mono fun _ j => e _ j.1
  exact deriv_zero_of_frequently_const (b.frequently.filter_mono
    ((nhdsWithin_mono x inter_subset_right).trans (nhdsGT_le_nhdsNE x)))

theorem FullTrace.y_lip {Y W : ℝ → ℂ} (a : FullTrace Y W) :
    LipschitzWith 1 Y := LipschitzWith.of_dist_le_mul fun s t => by
  simpa only [NNReal.coe_one,one_mul] using a.chord s t

theorem FullTrace.w_lip {Y W : ℝ → ℂ} (a : FullTrace Y W) :
    LipschitzWith ⟨Profile.universal,zero_le_one.trans Profile.universal_large⟩ W :=
  LipschitzWith.of_dist_le_mul a.stress_chord

theorem Chain.residual_velocity {Y W : ℝ → ℂ} (a : Chain Y W) :
    ∀ᵐ t, t∈residual Y W → HasDerivAt Y 0 t ∧ HasDerivAt W 0 t ∧
      HasDerivAt (reach Y W) 0 t := by
  have y := ae_flat_fiber (S:=residual Y W) (f:=Y) fun _ i => i.1
  have w := ae_flat_fiber (S:=residual Y W) (f:=W) fun _ i => i.2
  have r := ae_flat_fiber (S:=residual Y W) (f:=reach Y W)
    fun t i => (reach_zero_iff Y W t).mpr i
  filter_upwards [y,w,r,a.y_lip.ae_differentiableAt_real,
    a.w_lip.ae_differentiableAt_real,a.reach_lipschitz.ae_differentiableAt_real]
    with t y0 w0 r0 dy dw dr
  intro i
  exact ⟨dy.hasDerivAt.congr_deriv (y0 i),dw.hasDerivAt.congr_deriv (w0 i),
    dr.hasDerivAt.congr_deriv (r0 i)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ae_flat_fiber
#print axioms ClosedSimilarity.Limits.Chain.residual_velocity
