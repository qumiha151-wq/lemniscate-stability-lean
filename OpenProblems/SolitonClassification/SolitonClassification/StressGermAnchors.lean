import SolitonClassification.LocalStressRecognition
import SolitonClassification.RemovableSupport

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem quotient_derivative {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {a b s : ℝ}
    (law : curvatureLoad k s=a*k s^2+b*deriv k s) (kn : k s≠0) :
    HasDerivAt (fun x=>numerator k b x/k x) (supportDerivative k a s) s := by
  apply ((numerator_hasDerivAt hk b s).fun_div ((hk.differentiable (by simp) s).hasDerivAt) kn).congr_deriv
  unfold curvatureLoad at law
  unfold numerator supportDerivative
  field_simp
  linear_combination law

theorem anchor_reference {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {a b s : ℝ} (pos : 0<a)
    (kn : k s≠0) (localLaw : curvatureLoad k=ᶠ[𝓝 s] fun x=>a*k x^2+b*deriv k x) :
    ∃u : PeriodicSupportProfile a b 0, k=ᶠ[𝓝 s] u.k := by
  let H:=fun t=>numerator k b t/k t
  have nz:=hk.continuous.continuousAt.eventually_ne kn
  have num : ∀ᶠ t in 𝓝 s,numerator k b t=k t*H t := by
    filter_upwards [nz] with t ht
    dsimp only [H]
    field_simp
  have dH : ∀ᶠ t in 𝓝 s,HasDerivAt H (supportDerivative k a t) t :=
    (localLaw.and nz).mono (fun _ h=>quotient_derivative hk h.1 h.2)
  obtain ⟨u,eqn⟩:=realizes_stress a b s (k s) (deriv k s) (force k s) (H s) pos
  have same : stress k H=ᶠ[𝓝 s] stress u.k (profileSupportH u) :=
    stress_germ_unique (local_stress hk num dH) (physical_stress u) eqn.symm
  exact ⟨u,same.mono (fun _ eqn=>congrFun eqn 0)⟩

theorem jets_on_germ_closure {E : Set ℝ} {s : ℝ} (hs : s∈closure E) {f g : ℝ→ℝ}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (e : ∀t∈E,f=ᶠ[𝓝 t] g) (n : ℕ) :
    iteratedDeriv n f s=iteratedDeriv n g s :=
  closure_minimal (t:={x | iteratedDeriv n f x=iteratedDeriv n g x})
    (fun x hx=>(e x hx).iteratedDeriv_eq n)
    (isClosed_eq (df.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))
      (dg.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))) hs

theorem force_congr {k q : ℝ→ℝ} {s : ℝ} (h : k=ᶠ[𝓝 s] q) : force k=ᶠ[𝓝 s] force q := by
  filter_upwards [h,h.deriv.deriv] with t ht hd
  simp only [force,hd,ht]

theorem load_congr {k q : ℝ→ℝ} {s : ℝ} (h : k=ᶠ[𝓝 s] q) :
    curvatureLoad k=ᶠ[𝓝 s] curvatureLoad q := by
  have hF:=force_congr h
  filter_upwards [h,h.deriv,hF,hF.deriv,hF.deriv.deriv] with t ht hd hf hf' hf''
  simp only [curvatureLoad,ht,hd,hf,hf',hf'']

#print axioms anchor_reference
end ClosedSimilarity.IntrinsicRecognition
