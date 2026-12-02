import SolitonClassification.MeromorphicIdentityPlane

noncomputable section
open Complex Filter Set
open scoped Topology
namespace ClosedSimilarity.MeromorphicCurvature

theorem meromorphic_identity_of_real_accumulation {H : ℂ→ℂ} (mer : ∀x,MeromorphicAt H x)
    (points : ∃r : ℝ, ∃ᶠ (t : ℝ) in 𝓝[≠] r,H (Complex.ofReal t)=0) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x,H z=0 := by
  obtain ⟨r,hr⟩:=points
  have tend : Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝[≠] r) (𝓝[≠] (r:ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro t ht
    exact fun eq=>ht (Complex.ofReal_injective eq)
  have seed : ∃ᶠ z in 𝓝[≠] (r:ℂ),H z=0 := by
    intro no
    obtain ⟨t,ht,ne⟩:=(hr.and_eventually (tend.eventually no)).exists
    exact ne ht
  exact meromorphic_identity_plane mer (((mer (r:ℂ)).frequently_zero_iff_eventuallyEq_zero).mp seed) x

end ClosedSimilarity.MeromorphicCurvature

