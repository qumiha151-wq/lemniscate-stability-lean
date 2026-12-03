import SolitonClassification.GeneralStressModel
import SolitonClassification.BoundaryRateRecognition
import Mathlib.Analysis.Analytic.Order

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

structure StressReference (a b : ℝ) where
  q : ℝ→ℝ
  R : ℝ→ℝ
  aq : AnalyticOnNhd ℝ q univ
  ar : AnalyticOnNhd ℝ R univ
  num : ∀t,numerator q b t=q t*R t
  dR : ∀t,HasDerivAt R (supportDerivative q a t) t

theorem StressReference.scalar {a b : ℝ} (v : StressReference a b) : ScalarEquation v.q a b := by
  intro t
  have hk : ContDiff ℝ ∞ v.q:=v.aq.contDiff
  have du:=(hk.differentiable (by simp) t).hasDerivAt.mul (v.dR t)
  have e:=(numerator_hasDerivAt hk b t).unique
    (du.congr_of_eventuallyEq (Eventually.of_forall v.num))
  rw [v.num t]
  linear_combination v.q t*e

theorem general_anchor_reference {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {a b s : ℝ}
    (kn : k s≠0) (law : curvatureLoad k=ᶠ[𝓝 s] fun t=>a*k t^2+b*deriv k t) :
    ∃v : StressReference a b,k=ᶠ[𝓝 s] v.q := by
  let H:=fun t=>numerator k b t/k t
  have nz:=hk.continuous.continuousAt.eventually_ne kn
  have num : ∀ᶠ t in 𝓝 s,numerator k b t=k t*H t := by
    filter_upwards [nz] with t ht
    dsimp only [H]
    field_simp
  have dH : ∀ᶠ t in 𝓝 s,HasDerivAt H (supportDerivative k a t) t :=
    (law.and nz).mono (fun _ h=>quotient_derivative hk h.1 h.2)
  obtain ⟨Y,init,ode⟩:=realizes_general_stress a b s (k s) (deriv k s) (force k s) (H s)
  let q:=fun t=>Y t 0
  let R:=fun t=>Y t 3
  let V:=fun t=>Y t 1
  let F:=fun t=>Y t 2
  have d (t : ℝ) (i : Fin 4) := hasDerivAt_pi.mp (ode t) i
  have k' : deriv q=V := funext fun t=>(d t 0).deriv
  have f : force q=F := by
    funext t
    change deriv (deriv q) t+q t^3/2=F t
    rw [k']
    have e : deriv V t=F t-q t^3/2 := (d t 1).deriv
    linarith only [e]
  have n (t : ℝ) : numerator q b t=q t*R t := by
    dsimp only [numerator]
    rw [f]
    have e : deriv F t=q t*R t-b := (d t 2).deriv
    linarith only [e]
  have r (t : ℝ) : HasDerivAt R (supportDerivative q a t) t := by
    unfold supportDerivative
    rw [f]
    exact d t 3
  let v : StressReference a b:=⟨q,R,general_stress_analytic ode 0,general_stress_analytic ode 3,n,r⟩
  have same:=stress_germ_unique (local_stress hk num dH) (Eventually.of_forall ode) init.symm
  exact ⟨v,same.mono (fun _ ht=>congrFun ht 0)⟩

theorem analytic_flat_global {q : ℝ→ℝ} (aq : AnalyticOnNhd ℝ q univ) (s : ℝ)
    (zero : ∀i,iteratedDeriv i q s=0) : q=fun _=>0 := by
  have ord : analyticOrderAt q s=⊤ := by
    by_contra finite
    have cast:=Nat.cast_analyticOrderNatAt finite
    have n:=((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (aq s (mem_univ _))).mp cast.symm).2
    exact n (zero _)
  have near : q=ᶠ[𝓝 s] (fun _=>0) := analyticOrderAt_eq_top.mp ord
  exact funext fun t=>aq.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _=>analyticAt_const) isPreconnected_univ (mem_univ s) near (mem_univ t)

theorem analytic_row_minors {f g : ℝ→ℝ} (af : AnalyticOnNhd ℝ f univ)
    (ag : AnalyticOnNhd ℝ g univ) {s₀ : ℝ} (nz : minor f g s₀≠0) (s : ℝ) :
    ∃i j,rowMinor f g i j s≠0 := by
  by_contra! zero
  obtain ⟨j,non⟩ : ∃j,iteratedDeriv j f s≠0 := by
    by_contra! flat
    have all:=analytic_flat_global af s flat
    exact nz (by rw [all];simp [minor])
  let C:=iteratedDeriv j f s
  let D:= -iteratedDeriv j g s
  let h:=fun t=>D*f t+C*g t
  have ah : AnalyticOnNhd ℝ h univ := fun t ht=>
    (analyticAt_const.mul (af t ht)).add (analyticAt_const.mul (ag t ht))
  have flat (n : ℕ) : iteratedDeriv n h s=0 := by
    have e:=linear_derivatives (s:=s) (A:=D) (B:=C) af.contDiff ag.contDiff
      (show h=ᶠ[𝓝 s] fun t=>D*f t+C*g t from EventuallyEq.rfl) n
    dsimp only [C,D] at e
    have z:=zero j n
    dsimp only [rowMinor] at z
    linear_combination e+z
  have all:=analytic_flat_global ah s flat
  have n₀ : D*f s₀+C*g s₀=0 := congrFun all s₀
  have n₁:=linear_derivatives (s:=s₀) (A:=D) (B:=C) af.contDiff ag.contDiff
    (show h=ᶠ[𝓝 s₀] fun t=>D*f t+C*g t from EventuallyEq.rfl) 1
  rw [all] at n₁
  simp only [iteratedDeriv_one,deriv_const] at n₁
  have prod : C*minor f g s₀=0 := by
    unfold minor
    linear_combination -(f s₀)*n₁-(deriv f s₀)*n₀
  exact non ((mul_eq_zero.mp prod).resolve_right nz)

#print axioms general_anchor_reference
#print axioms analytic_row_minors
end ClosedSimilarity.IntrinsicRecognition
