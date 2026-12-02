import SolitonClassification.ComplexStressField
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FinCases

noncomputable section
open Complex Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

private theorem smooth_field (a b : ℂ) : ContDiff ℝ 1 (field a b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun Y : State=>Y 1)
    fun_prop
  · change ContDiff ℝ 1 (fun Y : State=>Y 2-(Y 0)^3/2)
    fun_prop
  · change ContDiff ℝ 1 (fun Y : State=>Y 0*Y 3-b)
    fun_prop
  · change ContDiff ℝ 1 (fun Y : State=>a-Y 0*Y 2)
    fun_prop

theorem real_germ_unique {a b : ℂ} {f g : ℝ→State} {t : ℝ}
    (df : ∀ᶠ s in 𝓝 t,HasDerivAt f (field a b (f s)) s)
    (dg : ∀ᶠ s in 𝓝 t,HasDerivAt g (field a b (g s)) s)
    (same : f t=g t) : f=ᶠ[𝓝 t] g := by
  obtain ⟨K,V,hv,lc⟩:=((smooth_field a b).contDiffAt (x:=f t)).exists_lipschitzOnWith
  have fv : ∀ᶠ s in 𝓝 t,f s∈V := df.self_of_nhds.continuousAt hv
  have gv : ∀ᶠ s in 𝓝 t,g s∈V := dg.self_of_nhds.continuousAt (same ▸ hv)
  exact ODE_solution_unique_of_eventually (v:=fun _=>field a b) (s:=fun _=>V)
    (Eventually.of_forall (fun _=>lc)) (df.and fv) (dg.and gv) same

/-- Holomorphic solutions of the autonomous stress system have a unique germ
at any complex point where their states agree. -/
theorem complex_germ_unique {a b : ℂ} {f g : ℂ→State} {x : ℂ}
    (af : AnalyticAt ℂ f x) (ag : AnalyticAt ℂ g x)
    (df : ∀ᶠ z in 𝓝 x,HasDerivAt f (field a b (f z)) z)
    (dg : ∀ᶠ z in 𝓝 x,HasDerivAt g (field a b (g z)) z)
    (same : f x=g x) : f=ᶠ[𝓝 x] g := by
  let shift:=fun t:ℝ=>x+(t:ℂ)
  have tr : Tendsto shift (𝓝 0) (𝓝 x) := by
    simpa [shift] using (show ContinuousAt shift 0 from by dsimp [shift];fun_prop).tendsto
  have realDeriv {h : ℂ→State} (d : ∀ᶠ z in 𝓝 x,HasDerivAt h (field a b (h z)) z) :
      ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt (h ∘ shift) (field a b (h (shift t))) t := by
    filter_upwards [tr.eventually d] with t ht
    have step : HasDerivAt (fun z:ℂ=>h (x+z)) (field a b (h (shift t))) (t:ℂ) := by
      simpa [shift,Function.comp_def] using (ht.scomp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_add x))
    simpa [shift,Function.comp_def] using step.scomp t (Complex.ofRealCLM.hasDerivAt (x:=t))
  have eq:=real_germ_unique (realDeriv df) (realDeriv dg) (by simpa [Function.comp,shift] using same)
  apply (af.frequently_eq_iff_eventually_eq ag).mp
  have tp : Tendsto shift (𝓝[≠] 0) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tr.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin (s:={(0:ℝ)}ᶜ) (a:=0)] with t nt
    simpa [shift] using nt
  by_contra! ne
  obtain ⟨t,nq,yes⟩:=((tp.eventually ne).and (eq.filter_mono nhdsWithin_le_nhds)).exists
  exact nq yes

theorem eqOn_of_state {a b : ℂ} {f g : ℂ→State} {U : Set ℂ}
    (op : IsOpen U) (pre : IsPreconnected U) (af : AnalyticOnNhd ℂ f U) (ag : AnalyticOnNhd ℂ g U)
    (df : ∀z∈U,HasDerivAt f (field a b (f z)) z)
    (dg : ∀z∈U,HasDerivAt g (field a b (g z)) z)
    {x : ℂ} (hx : x∈U) (same : f x=g x) : EqOn f g U :=
  af.eqOn_of_preconnected_of_eventuallyEq ag pre hx (complex_germ_unique (af x hx) (ag x hx)
    ((show ∀ᶠ z in 𝓝 x,z∈U from op.mem_nhds hx).mono df)
    ((show ∀ᶠ z in 𝓝 x,z∈U from op.mem_nhds hx).mono dg) same)

end ClosedSimilarity.ComplexStress

