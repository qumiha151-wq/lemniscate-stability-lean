import LengthGrowth.ActualFlow.AngularSpeedTail

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LengthGrowth.ActualFlow

/-- Integration over the fixed material period preserves joint smoothness in time. -/
theorem smooth_time_intervalIntegral {I : Set ℝ} (o : IsOpen I) {a b : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun t => ∫ u in a..b, f (t,u)) I := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiffOn_zero.mpr (continuousOn_intervalIntegral_of_isOpen o
      (hf.continuousOn.mono (fun _ h => ⟨h.1,mem_univ _⟩)))
  | succ n ih =>
    let g := partialTime f
    have og := o.prod (@isOpen_univ ℝ _)
    have hg : ContDiffOn ℝ ∞ g (I ×ˢ (univ : Set ℝ)) :=
      (hf.fderiv_of_isOpen og (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const
    have hd (t : ℝ) (ht : t∈I) : HasDerivAt (fun x => ∫ u in a..b, f (x,u))
        (∫ u in a..b, g (t,u)) t := by
      apply hasDerivAt_intervalIntegral_of_continuousOn o
        (hf.continuousOn.mono (fun _ h => ⟨h.1,mem_univ _⟩))
        (hg.continuousOn.mono (fun _ h => ⟨h.1,mem_univ _⟩)) _ ht
      intro x hx u _
      have df := (hf.differentiableOn (by simp) (x,u) ⟨hx,mem_univ u⟩).differentiableAt
        (og.mem_nhds ⟨hx,mem_univ u⟩)
      exact df.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x u))
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen o]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih hg).congr (fun t ht => (hd t ht).deriv)

namespace ForwardImmersion
variable (c : ForwardImmersion)

theorem dissipation_smooth_positive : ContDiffOn ℝ ∞ c.dissipation (Ioi 0) := by
  let p := c.interior
  exact smooth_time_intervalIntegral isOpen_Ioi
    ((p.force_joint_smooth.pow 2).mul p.speed_joint_smooth)

theorem forceSecondMass_smooth_positive : ContDiffOn ℝ ∞ c.forceSecondMass (Ioi 0) := by
  let p := c.interior
  have h₁ := p.arcDerivative_joint_smooth (f := fun t => force (p.position t)) p.force_joint_smooth
  have h₂ := p.arcDerivative_joint_smooth
    (f := fun t => arcDerivative (p.position t) (force (p.position t))) h₁
  exact smooth_time_intervalIntegral isOpen_Ioi ((h₂.pow 2).mul p.speed_joint_smooth)

end ForwardImmersion
end LengthGrowth.ActualFlow
