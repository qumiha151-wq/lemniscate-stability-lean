import LengthGrowth.ActualFlow.RadialSmoothEvolution

noncomputable section
open Set Filter Topology
open scoped ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

def coveredRadius (m : ℝ) (h : ℝ → ℝ → ℝ) (s y : ℝ) := 1+h s (y/m)

theorem covered_jet_derivative (m : ℝ) (h : ℝ → ℝ) (sh : ContDiff ℝ ∞ h) (j : ℕ) (y : ℝ) :
    HasDerivAt (fun z => realJet m h j (z/m)) (realJet m h (j+1) (y/m)) y := by
  have outer := (contDiff_infty.mp sh (j+1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j) (y/m)
  have deriv := ((outer.hasDerivAt.comp y ((hasDerivAt_id y).div_const m)).const_mul ((1/m)^j))
  apply deriv.congr_deriv
  simp only [realJet,iteratedDeriv_succ,pow_succ]
  ring

/-- For a global smooth polar description of a moving immersion, the actual
normal velocity supplies the full radial time equation. The only smallness
assumption is on the integral Fourier coefficients of the initial curve. -/
theorem geometric_radial_length {m K : ℝ} (hm : 0<m) (h : ℝ → ℝ → ℝ)
    (sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h z.1 z.2)) (per : ∀t,Function.Periodic (h t) period)
    (pos : ∀t x,0<1+h t x)
    (initial : moment m 1 (complexify (h 0))<basinRadius) (R τ : ℝ → ℝ) (positiveR : ∀t,0<R t)
    (scale : ∀ t,0<t →(R t)^4=K+2*t) (clock : Tendsto τ atTop atTop)
    (onto : ∀s,0<s → ∃t,0<t ∧ τ t=s)
    (dτ : ∀t,0<t → HasDerivAt τ (1/R t^4) t)
    (dR : ∀t,0<t → HasDerivAt R (1/(2*R t^3)) t)
    (motion : ∀t,0<t → ∀y,
      (conj (deriv (fun z=>evolvingPosition R τ (coveredRadius m h) z y) t)*
       normal (evolvingPosition R τ (coveredRadius m h) t) y).re =
        -force (evolvingPosition R τ (coveredRadius m h) t) y) :
    Tendsto (fun t=>materialLength (evolvingPosition R τ (coveredRadius m h) t) (period*m)^4/t)
      atTop (𝓝 (2*(period*m)^4)) := by
  apply smooth_radial_length hm h sh per pos _ initial R τ positiveR scale clock
  intro s hs x _
  obtain ⟨t,ht,st⟩:=onto s hs
  subst s
  let y:=m*x
  have yx : y/m=x := mul_div_cancel_left₀ x hm.ne'
  have space : ContDiff ℝ ∞ (h (τ t)) := sh.comp (contDiff_const.prodMk contDiff_id)
  have ts : ContDiff ℝ ∞ (fun s => h s x) := sh.comp (contDiff_id.prodMk contDiff_const)
  let a:=deriv (fun s => h s x) (τ t)
  have time : HasDerivAt (fun s => h s x) a (τ t) := (ts.differentiable (by simp) _).hasDerivAt
  let J:=fun j z => realJet m (h (τ t)) j (z/m)
  have jr (z) : HasDerivAt (coveredRadius m h (τ t)) (J 1 z) z := by
    change HasDerivAt (fun w => 1 + h (τ t) (w/m)) (realJet m (h (τ t)) 1 (z/m)) z
    simpa only [realJet,iteratedDeriv_zero,pow_zero,one_mul] using
      (covered_jet_derivative m (h (τ t)) space 0 z).const_add 1
  have chain (j z) : HasDerivAt (J j) (J (j+1) z) z := covered_jet_derivative m _ space j z
  have val : HasDerivAt (fun z=>coveredRadius m h z y) a (τ t) := by
    simpa only [coveredRadius,yx] using time.const_add 1
  have eq := radial_pde_of_normal_motion (positiveR t) (fun z=>pos (τ t) (z/m)) (dτ t ht) (dR t ht)
    val jr (chain 1) (chain 2) (chain 3) (motion t ht y)
  apply time.congr_deriv
  simpa only [coveredRadius,J,yx,realJet,pow_zero,one_mul,iteratedDeriv_zero,add_sub_cancel_left] using eq

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.geometric_radial_length
