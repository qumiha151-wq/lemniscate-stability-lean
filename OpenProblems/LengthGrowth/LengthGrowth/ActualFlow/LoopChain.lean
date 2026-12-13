import LengthGrowth.ActualFlow.LoopJoint
import LengthGrowth.ActualFlow.LoopSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! The spatial mean value theorem along a moving label. The time
derivative is needed only at the fixed label at the base time. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem loop_mean {U V : ℝ → ℝ} (hd : ∀ z, HasDerivAt U (V z) z) (x y : ℝ) :
    ∃ z ∈ uIcc x y, U y - U x = V z * (y - x) := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have aux {a b : ℝ} (h : a < b) : ∃ z ∈ Icc a b, U b - U a = V z * (b - a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope U V h hc.continuousOn (fun z _ => hd z)
    exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · rw [uIcc_of_le h.le]
    exact aux h
  · subst y
    exact ⟨x,left_mem_uIcc,by simp⟩
  · obtain ⟨z,hz,he⟩ := aux h
    rw [uIcc_of_ge h.le]
    exact ⟨z,hz,by linarith only [he]⟩

theorem loop_chain {F G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {c t b : ℝ}
    (hg : LoopLocal G) (hd : ∀ r, 0 < r → ∀ z, HasDerivAt (F r) (G r z) z)
    (ht : 0 < t) (hv : HasDerivAt (fun s => F s (f t)) c t) (hf : HasDerivAt f b t) :
    HasDerivAt (fun r => F r (f r)) (c + G t (f t) * b) t := by
  have hm (r : ℝ) : ∃ z ∈ uIcc (f t) (f r),
      0 < r → F r (f r) - F r (f t) = G r z * (f r - f t) := by
    by_cases hr : 0 < r
    · obtain ⟨z,hz,he⟩ := loop_mean (hd r hr) (f t) (f r)
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨f t,left_mem_uIcc,fun h => (hr h).elim⟩
  choose z hz he using hm
  have hc := hf.continuousAt.tendsto
  have hz' : Tendsto z (𝓝 t) (𝓝 (f t)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun r => (hz r).1) (fun r => (hz r).2)
    · simpa only [min_self] using (tendsto_const_nhds (x := f t)).min hc
    · simpa only [max_self] using (tendsto_const_nhds (x := f t)).max hc
  have hg' : ContinuousAt (Function.uncurry G) (t,f t) := by
    apply (hg (show 0 < t/2 by positivity) (show t/2 ≤ t+1 by linarith)).continuousAt
    exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  have hk : Tendsto (fun r => G r (z r)) (𝓝[≠] t) (𝓝 (G t (f t))) :=
    (hg'.tendsto.comp (tendsto_id.prodMk_nhds hz')).mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hv.tendsto_slope.add (hk.mul hf.tendsto_slope)).congr' ?_
  have hp : ∀ᶠ r in 𝓝[≠] t, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds ht)
  filter_upwards [hp] with r hr
  simp only [slope_def_field]
  rw [show F r (f r) - F t (f t) =
    F r (f t) - F t (f t) + G r (z r) * (f r - f t) by linarith only [he r hr]]
  ring

namespace UnitFlow

variable {W : LoopData} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

theorem loopTheta_local (h : UnitFlow R ω l W Q) : LoopLocal (loopTheta l W) := by
  have hc : ArcLocal (arcTheta l W) := fun _ _ _ _ => h.arcTheta_cont.continuousOn
  exact hc.mirror_cont (n := 1) (fun _ ht => (h.loopTheta_smooth ht).continuous)

theorem loop_cos_local (h : UnitFlow R ω l W Q) :
    LoopLocal (fun t z => l t * Real.cos (loopTheta l W t z)) := by
  intro a T ha hT
  exact (h.length.comp continuous_fst).continuousOn.mul
    (Real.continuous_cos.comp_continuousOn (h.loopTheta_local ha hT))

theorem loop_sin_local (h : UnitFlow R ω l W Q) :
    LoopLocal (fun t z => l t * Real.sin (loopTheta l W t z)) := by
  intro a T ha hT
  exact (h.length.comp continuous_fst).continuousOn.mul
    (Real.continuous_sin.comp_continuousOn (h.loopTheta_local ha hT))

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_chain
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopTheta_local
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loop_cos_local
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loop_sin_local
