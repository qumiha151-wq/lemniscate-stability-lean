import LengthGrowth.ActualFlow.RadialSlabTrapping
import LengthGrowth.ActualFlow.RadialSmoothSpectra
import LengthGrowth.ActualFlow.RadialFieldLength

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Interval
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

theorem slab_of_agreement {ι : Type*} {w : ι → ℝ} {C D : ι → ℝ → ℂ} {T : ℝ}
    (ht : 0≤T) (r : RegularSeries w C) (eqn : ∀ t∈Icc 0 T,∀n,D n t=C n t) :
    SlabSeries w D T := by
  have sub : Icc 0 T⊆Ici 0 := fun _ h=>h.1
  have mass (t) (h:t∈Icc 0 T) : seriesMass w D t=seriesMass w C t := by
    apply tsum_congr
    intro n
    rw [eqn t h n]
  refine ⟨fun n=>(r.mode n |>.mono sub).congr (fun t h=>eqn t h n),
    (r.mass.mono sub).congr mass,?_,?_⟩
  · exact (r.atTime 0).congr (fun n=>by rw [eqn 0 ⟨le_rfl,ht⟩ n])
  · intro b hb
    refine (r.onInterval 0 b le_rfl hb.1).congr (fun n=>?_ )
    congr 1
    apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le hb.1] at h
    exact congrArg norm (eqn t ⟨h.1,h.2.trans hb.2⟩ n).symm

namespace Coefficients
/-- All coefficient regularity for a finite chart follows from continuity
of its field and its indicated spatial jet on that slab, with smooth
periodic spatial slices there. No time extension of the PDE is used. -/
theorem local_spectral_regularity {m T : ℝ} (hm:0<m) (ht:0≤T) (j:ℕ) (H:ℝ→ℝ→ℂ)
    (c:ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ (univ:Set ℝ)))
    (s:∀t∈Icc 0 T, ContDiff ℝ ∞ (H t)) (p:∀t∈Icc 0 T,Function.Periodic (H t) period)
    (k:ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv (j+2) (H z.1) z.2) (Icc 0 T ×ˢ (univ:Set ℝ))) :
    SlabSeries (fun n=>weight (coverFreq m n)^j) (coefficients H) T := by
  let τ:=fun t:ℝ=>min T (max t 0)
  have base t : τ t∈Icc 0 T := ⟨le_min ht (le_max_right ..),min_le_left ..⟩
  have cτ : Continuous τ := continuous_const.min (continuous_id.max continuous_const)
  let f:=fun z:ℝ×ℝ=>(τ z.1,z.2)
  have cf : Continuous f := (cτ.comp continuous_fst).prodMk continuous_snd
  have maps z : f z∈Icc 0 T ×ˢ (univ:Set ℝ) := ⟨base z.1,mem_univ _⟩
  let K:=fun t=>H (τ t)
  have cj : Continuous (fun z:ℝ×ℝ=>K z.1 z.2) := c.comp_continuous cf maps
  have ck0 := ContinuousOn.comp_continuous (g:=fun z:ℝ×ℝ=>iteratedDeriv (j+2) (H z.1) z.2) (f:=f) k cf maps
  have ck : Continuous (fun z:ℝ×ℝ=>iteratedDeriv (j+2) (K z.1) z.2) := by
    simpa only [Function.comp_def,f,K] using ck0
  have reg : RegularSeries (fun n=>weight (coverFreq m n)^j) (coefficients K) :=
    smooth_spectral_regularity hm j K cj (fun t=>s _ (base t)) (fun t=>p _ (base t)) ck
  apply slab_of_agreement (C:=coefficients K) (D:=coefficients H) ht reg
  intro t h n
  have e : τ t=t := by simp only [τ,max_eq_left h.1,min_eq_right h.2]
  change coeff (H t) n=coeff (H (τ t)) n
  rw [e]

end Coefficients
end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.Coefficients.local_spectral_regularity
