import LengthGrowth.ActualFlow.RadiusPacking

/-! Forward invariance by differentiable upper contacts, with time measured
in physical units. The contact can be chosen separately at each time. -/

noncomputable section
open Set Filter Topology Real

namespace LengthGrowth.Bernoulli

/-- A strict inward upper contact on a level keeps the sublevel invariant.
This allows a continuous envelope with a changing minimizing phase. -/
theorem upper_contact_barrier {d : ℝ → ℝ} {a : ℝ}
    (cont : ContinuousOn d (Ici 0)) (init : d 0 ≤ a)
    (inward : ∀ t, 0 ≤ t → d t = a → ∃ (f : ℝ → ℝ) (v : ℝ),
      f t = d t ∧ (∀ᶠ s in 𝓝[>] t, d s ≤ f s) ∧
      HasDerivWithinAt f v (Ioi t) t ∧ v < 0) :
    ∀ T, 0 ≤ T → d T ≤ a := by
  intro T hT
  let S := d ⁻¹' Iic a
  have closed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have step : Icc 0 T ⊆ S :=
    closed.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ S from init) (by
      intro t ht
      have ht0 : 0 ≤ t := ht.2.1
      have hta : d t ≤ a := ht.1
      rcases lt_or_eq_of_le hta with hlt | heq
      · have inc : Ioi t ⊆ Ici 0 := fun _ h => ht0.trans (le_of_lt h)
        exact Filter.mem_of_superset (((cont t ht0).mono inc).eventually_lt_const hlt)
          (fun s hs => show d s ≤ a from le_of_lt hs)
      · obtain ⟨f,v,he,hu,hd,hv⟩ := inward t ht0 heq
        have neg := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
          ).eventually_lt_const hv
        filter_upwards [self_mem_nhdsWithin,hu,neg] with s hs bound slope_neg
        rw [slope_def_field] at slope_neg
        have diff := (div_lt_iff₀ (sub_pos.mpr hs)).mp slope_neg
        exact show d s ≤ a by linarith only [diff,he,heq,bound])
  exact step ⟨hT,le_rfl⟩

end LengthGrowth.Bernoulli

namespace LengthGrowth.ActualFlow.ForwardImmersion

variable (c : ForwardImmersion)

/-- For the squared curvature distance to the orbit of Bernoulli, a
fixed minimizing shift at a time supplies the intended upper contact.
The differential estimate is required only within the specified ball. -/
def HasBernoulliUpperContacts (d : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → 0 ≤ d t → d t ≤ 0.105625 →
    ∃ (f : ℝ → ℝ) (v : ℝ), f t = d t ∧ (∀ᶠ s in 𝓝[>] t, d s ≤ f s) ∧
      HasDerivWithinAt f v (Ioi t) t ∧
      v ≤ -(1/10) * 15 * d t * (2*π/c.length t)^4

theorem bernoulli_ball_invariant {d : ℝ → ℝ} (cont : ContinuousOn d (Ici 0))
    (init : d 0 ≤ 0.105625) (contacts : c.HasBernoulliUpperContacts d) :
    ∀ t, 0 ≤ t → d t ≤ 0.105625 := by
  apply LengthGrowth.Bernoulli.upper_contact_barrier cont init
  intro t ht eq
  obtain ⟨f,v,he,hu,hd,hv⟩ := contacts t ht (by rw [eq]; norm_num) eq.le
  refine ⟨f,v,he,hu,hd,hv.trans_lt ?_⟩
  have hp := c.length_pos ht
  have pos : 0 < (2*π/c.length t)^4 := by positivity
  rw [eq]
  linarith only [pos]

/-- Conditional transfer to fourth-root growth for the actual flow.
The geometric estimate of the normalized bending and construction of
the contacts are explicit hypotheses. -/
theorem quarter_length_of_bernoulli_ball (flow : c.IsNormalFEF)
    {d : ℝ → ℝ} (cont : ContinuousOn d (Ici 0)) (init : d 0 ≤ 0.105625)
    (bending : ∀ t, 0 ≤ t → d t ≤ 0.105625 →
       2 * c.normalizedProduct t ≤ 4 * π^2 * (1.7 + 0.325)^2)
    (contacts : c.HasBernoulliUpperContacts d) : c.HasQuarterLengthBound := by
  have inv := c.bernoulli_ball_invariant cont init contacts
  apply (c.quarter_length_iff_bounded_energyLength flow).mpr
  refine ⟨9 * π^2,fun t ht => ?_⟩
  change c.normalizedProduct t ≤ _
  linarith only [bending t ht (inv t ht), sq_nonneg π]

end LengthGrowth.ActualFlow.ForwardImmersion

#print axioms LengthGrowth.Bernoulli.upper_contact_barrier
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.bernoulli_ball_invariant
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_bernoulli_ball
