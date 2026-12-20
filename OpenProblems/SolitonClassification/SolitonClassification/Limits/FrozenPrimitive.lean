import SolitonClassification.Limits.LocalIncrements

/-! # A primitive may be chosen separately at each reference point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {f : ι → ℝ → E}

/-- The derivative of the corrected path tends to zero at the reference point.
The correction itself must tend to zero locally uniformly. -/
def Flat (l : Filter ι) (f : ι → ℝ → E) (x : ℝ) :=
  ∃ (q : ι → ℝ → E) (v : ι × ℝ → E),
    (∀ y, Tendsto (fun p => q p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 0)) ∧
    (∀ᶠ p in l ×ˢ 𝓝 x, HasDerivAt (f p.1-q p.1) (v p) p.2) ∧
    Tendsto v (l ×ˢ 𝓝 x) (𝓝 0)

theorem control_near {x δ : ℝ} {q : ι → ℝ → E} {v : ι × ℝ → E}
    (p : 0<δ)
    (a : ∀ᶠ t in l ×ˢ 𝓝 x, HasDerivAt (f t.1-q t.1) (v t) t.2)
    (h : Tendsto v (l ×ˢ 𝓝 x) (𝓝 0)) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ n in l, ∀ y z, dist y x<r → dist z x<r →
      ‖(f n-q n) z-(f n-q n) y‖≤δ*‖z-y‖ := by
  obtain ⟨P,i,Q,j,u⟩ := eventually_prod_iff.mp (a.and
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds p)))
  obtain ⟨r,k,g⟩ := Metric.eventually_nhds_iff.mp j
  refine ⟨r,k,i.mono fun n m y z s t => ?_⟩
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun w => v (n,w)) (fun w b => (u m (g b)).1.hasDerivWithinAt)
    (fun w b => (u m (g b)).2.le) s t

theorem Flat.local_control {x δ : ℝ} (a : Flat l f x) (p : 0<δ) :
    ∃ r : ℝ, 0<r ∧ ∀ y z, y≤z → dist y x<r → dist z x<r → Controlled l f δ y z := by
  obtain ⟨q,v,u,i,h⟩ := a
  obtain ⟨r,k,g⟩ := control_near p i h
  refine ⟨r,k,fun y z s t w ε e => ?_⟩
  have j := ((u z).comp (tendsto_id.prodMk tendsto_const_nhds)).sub
    ((u y).comp (tendsto_id.prodMk tendsto_const_nhds))
  rw [sub_zero] at j
  filter_upwards [g,(tendsto_zero_iff_norm_tendsto_zero.mp j).eventually
    (gt_mem_nhds e)] with n d b
  have c := d y z t w
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s)] at c
  rw [show f n z-f n y=(f n-q n) z-(f n-q n) y+(q n z-q n y) by
    simp only [Pi.sub_apply];abel]
  exact (norm_add_le ..).trans (add_le_add c b.le)

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.control_near
#print axioms ClosedSimilarity.Limits.Selected.Averaging.Flat.local_control
