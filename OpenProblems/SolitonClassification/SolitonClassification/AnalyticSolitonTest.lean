import SolitonClassification.SixthOrderCurvatureTest
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

def anchorTest (k : ℝ→ℝ) : Prop :=
  (∀s,wronskian (firstColumn k) (deriv k) (curvatureLoad k) s=0) ∧
  (∃s,minor (firstColumn k) (deriv k) s≠0 ∧ 0<fitA (firstColumn k) (deriv k) (curvatureLoad k) s)

/-- For analytic curvature a single positive regular anchor suffices. -/
theorem analytic_anchor_iff {k : ℝ→ℝ} {L : ℝ} (ak : AnalyticOnNhd ℝ k univ)
    (period : Function.Periodic k L) (non : ∃s t,k s≠k t) :
    anchorTest k ↔ ∃a>0,∃b : ℝ,∃u : PeriodicSupportProfile a b L,u.k=k := by
  have hk : ContDiff ℝ ∞ k:=ak.contDiff
  constructor
  · rintro ⟨W,⟨s,nz,pos⟩⟩
    let f:=firstColumn k
    let g:=deriv k
    let h:=curvatureLoad k
    have af : AnalyticOnNhd ℝ f univ := ak.pow 2
    have ag : AnalyticOnNhd ℝ g univ := ak.deriv
    have aF : AnalyticOnNhd ℝ (force k) univ := by
      intro x hx
      exact (ak.deriv.deriv x hx).add (((ak x hx).pow 3).div analyticAt_const (by norm_num))
    have ah : AnalyticOnNhd ℝ h univ :=
      ((ak.mul aF.deriv.deriv).sub (ak.deriv.mul aF.deriv)).add ((ak.pow 3).mul aF)
    let A:=fitA f g h s
    let B:=fitB f g h s
    have cont {p : ℝ→ℝ} (an : AnalyticOnNhd ℝ p univ) : Continuous p := (an.contDiff (n:=∞)).continuous
    have cm : Continuous (minor f g) := ((cont af).mul (cont ag.deriv)).sub ((cont af.deriv).mul (cont ag))
    obtain ⟨x,y,hs,H⟩:=(cm.continuousAt.eventually_ne nz).exists_Ioo_subset
    have diff {p : ℝ→ℝ} (ap : AnalyticOnNhd ℝ p univ) : DifferentiableOn ℝ p (Ioo x y) :=
      (ap.contDiff (n:=∞)).differentiable (by simp) |>.differentiableOn
    have law : h=ᶠ[𝓝 s] fun t=>A*f t+B*g t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact regular_interval hs (diff af) (diff ag) (diff ah) (diff af.deriv) (diff ag.deriv)
        (diff ah.deriv) (fun t ht=>H ht) (fun t _=>W t) t ht
    have analyticFit : AnalyticOnNhd ℝ (fun t=>A*f t+B*g t) univ :=
      fun t ht=>(analyticAt_const.mul (af t ht)).add (analyticAt_const.mul (ag t ht))
    have all:=ah.eqOn_of_preconnected_of_eventuallyEq analyticFit isPreconnected_univ (mem_univ s) law
    have eqn : ScalarEquation k A B := by
      intro t
      have e:=all (mem_univ t)
      dsimp only [f,g,h,firstColumn,curvatureLoad] at e
      unfold numerator supportDerivative
      linear_combination e
    have pn : 0<A:=pos
    have any : ∃t,k t≠0 := by
      by_contra! all
      obtain ⟨t,v,n⟩:=non
      exact n ((all t).trans (all v).symm)
    exact ⟨A,pn,B,(scalarEquation_iff_exists_periodicSupportProfile hk period any (by positivity)).mp eqn⟩
  · intro data
    have h:=(sixth_test_iff hk period non).mpr data
    exact ⟨h.1,h.2.2⟩

#print axioms analytic_anchor_iff
end ClosedSimilarity.IntrinsicRecognition
