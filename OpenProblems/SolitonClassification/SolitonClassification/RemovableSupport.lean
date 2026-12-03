import SolitonClassification.ScalarReconstructionZeros
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem removable_derivative {H d : ℝ→ℝ} {s : ℝ} (hc : ContinuousAt H s)
    (dc : ContinuousAt d s) (off : ∀ᶠ y in 𝓝[≠] s, HasDerivAt H (d y) y) :
    HasDerivAt H (d s) s := by
  let U:={y | HasDerivAt H (d y) y}
  have hu : DifferentiableOn ℝ H U := fun y hy=>hy.differentiableAt.differentiableWithinAt
  have dr : Tendsto (deriv H) (𝓝[≠] s) (𝓝 (d s)) :=
    (dc.continuousWithinAt.tendsto (s:={s}ᶜ)).congr' (off.mono (fun y hy=>hy.deriv.symm))
  have L : 𝓝[<] s ≤ 𝓝[≠] s := nhdsWithin_mono s (fun _ h=>ne_of_lt h)
  have R : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono s (fun _ h=>ne_of_gt h)
  have hl:=hasDerivWithinAt_Iic_of_tendsto_deriv hu hc.continuousWithinAt
    (show U∈𝓝[<] s from L off) (dr.mono_left L)
  have hr:=hasDerivWithinAt_Ici_of_tendsto_deriv hu hc.continuousWithinAt
    (show U∈𝓝[>] s from R off) (dr.mono_left R)
  simpa using hl.union hr

/-- Continuous removal and differentiation of a support quotient from its
finite order contact with a smooth reference. -/
theorem quotient_extension {N k reference d : ℝ→ℝ} {s : ℝ} (m : ℕ)
    (hN : ContDiff ℝ ∞ N) (hk : ContDiff ℝ ∞ k) (hr : ContDiff ℝ ∞ reference)
    (dc : ContinuousAt d s)
    (flat : ∀j≤m,iteratedDeriv j (fun x=>N x-k x*reference x) s=0)
    (zero : ∀j<m,iteratedDeriv j k s=0) (lead : iteratedDeriv m k s≠0)
    (der : ∀ᶠ y in 𝓝[≠] s,HasDerivAt (fun x=>N x/k x) (d y) y) :
    ∃ H : ℝ→ℝ,H s=reference s ∧ (∀ᶠ y in 𝓝 s,N y=k y*H y) ∧
        (∀ᶠ y in 𝓝 s,HasDerivAt H (d y) y) := by
  let H := Function.update (fun x=>N x/k x) s (reference s)
  have atS : H s=reference s := Function.update_self ..
  have nz:=finite_order_eventually_ne_zero k s m hk zero lead
  have tend:=vanishing_quotient_tendsto_zero (fun x=>N x-k x*reference x) k s m
    (hN.sub (hk.mul hr)) hk flat zero lead
  have inc : 𝓝[≠] s ≤ 𝓝 s := nhdsWithin_le_nhds
  have hc : ContinuousAt H s := by
    rw [continuousAt_iff_punctured_nhds,atS]
    have sum:=tend.add (hr.continuous.continuousAt.tendsto.mono_left inc)
    rw [zero_add] at sum
    apply sum.congr'
    filter_upwards [nz,self_mem_nhdsWithin] with y hy neq
    change (N y-k y*reference y)/k y+reference y=Function.update (fun x=>N x/k x) s (reference s) y
    rw [Function.update_of_ne (show y≠s from neq)]
    field_simp
    ring
  have off : ∀ᶠ y in 𝓝[≠] s,HasDerivAt H (d y) y := by
    filter_upwards [der,self_mem_nhdsWithin] with y hy neq
    apply hy.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds neq] with w hw
    exact Function.update_of_ne hw ..
  have value : N s=k s*H s := by
    have v:=flat 0 (Nat.zero_le m)
    simpa only [iteratedDeriv_zero,atS,sub_eq_zero] using v
  refine ⟨H,atS,?_,?_⟩
  · rw [← nhdsNE_sup_pure s,Filter.eventually_sup]
    refine ⟨?_,by simpa using value⟩
    filter_upwards [nz,self_mem_nhdsWithin] with y hy neq
    change N y=k y*Function.update (fun x=>N x/k x) s (reference s) y
    rw [Function.update_of_ne (show y≠s from neq)]
    field_simp
  · rw [← nhdsNE_sup_pure s,Filter.eventually_sup]
    exact ⟨off,by simpa using removable_derivative hc dc off⟩

#print axioms quotient_extension
end ClosedSimilarity.IntrinsicRecognition
