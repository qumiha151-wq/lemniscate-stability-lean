import SolitonClassification.ComplexStressContinuation
import SolitonClassification.ComplexStressRealProfile
import SolitonClassification.ComplexStressMonicBound

noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress
open MeromorphicCurvature

theorem physical_real_analytic {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (localEx : UniformLocalExistence a b) (s : ℝ) :
    AnalyticAt ℝ (fun t:ℝ=>(p.k t:ℂ)) s := by
  obtain ⟨d,dp,charts⟩:=localEx ‖physicalState p s‖ (norm_nonneg _)
  obtain ⟨Z,init,sz⟩:=charts s (physicalState p s) le_rfl
  have near : ∀ᶠ z in 𝓝 (s:ℂ), z∈ball (s:ℂ) d := ball_mem_nhds _ dp
  have agree:=physical_germ p (near.mono (fun z hz=>sz.derivative z hz)) init
  have same : (fun t:ℝ=>Z (t:ℂ) 0)=ᶠ[𝓝 s] (fun t:ℝ=>(p.k t:ℂ)) :=
    agree.mono (fun t h=>congrFun h 0)
  have az : AnalyticAt ℂ (fun z=>Z z 0) (s:ℂ) :=
    (analyticAt_pi_iff.mp (sz.analytic (s:ℂ) (mem_ball_self dp))) 0
  exact (analyticAt_congr same).mp (az.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))

def algebraicResidual {𝕜 : Type*} {n : ℕ} (A : Fin n→𝕜→ℂ) (k : 𝕜→ℂ) (z : 𝕜) : ℂ :=
  k z^n+∑i,A i z*k z^(i:ℕ)

private theorem analyticResidual {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {n : ℕ} {A : Fin n→𝕜→ℂ} {k : 𝕜→ℂ} {z : 𝕜} (ha : ∀i,AnalyticAt 𝕜 (A i) z)
    (hk : AnalyticAt 𝕜 k z) : AnalyticAt 𝕜 (algebraicResidual A k) z := by
  unfold algebraicResidual
  fun_prop (disch := assumption)

/-- A monic relation at accumulating real arclengths forces global entire
extension of the physical curvature. No complex continuation is assumed. -/
theorem entire_trace_of_integral {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (localEx : UniformLocalExistence a b) (hyp : EntireIntegralTrace p.k) :
    ∃g : ℂ→ℂ,Differentiable ℂ g ∧ ∀s:ℝ,g (s:ℂ)=(p.k s:ℂ) := by
  obtain ⟨n,A,pn,an,t₀,acc⟩:=hyp
  let H:=algebraicResidual (fun i (t:ℝ)=>A i (t:ℂ)) (fun t:ℝ=>(p.k t:ℂ))
  have ah : AnalyticOnNhd ℝ H univ := fun t _=>analyticResidual
    (fun i=>(an i (t:ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t))
    (physical_real_analytic p localEx t)
  have vanish : H=fun _=>0 := ah.eq_of_frequently_eq (fun _ _=>analyticAt_const) acc
  let u:=physicalState p 0
  have bounded (R : ℝ) (rp : 0<R) : ∃M : ℝ,∀r : ℝ,0<r → r≤R →
      ∀Y : ℂ→State,Y 0=u → Solves a b Y (ball 0 r) → ∀z∈ball (0:ℂ) r,‖Y z 0‖≤M := by
    obtain ⟨M,cap⟩:=compact_monic_bound pn A (fun i z=>(an i z).continuousAt) rp
    refine ⟨M,?_⟩
    intro r pr rr Y init sy
    let G:=algebraicResidual A (fun z=>Y z 0)
    have ga : AnalyticOnNhd ℂ G (ball 0 r) := fun z hz=>analyticResidual (fun i=>an i z)
      ((analyticAt_pi_iff.mp (sy.analytic z hz)) 0)
    have seed : Y ((0:ℝ):ℂ)=physicalState p 0 := by simpa [u] using init
    have ht : ∀ᶠ z in 𝓝 ((0:ℝ):ℂ), z∈ball (0:ℂ) r := by
      rw [Complex.ofReal_zero]
      exact ball_mem_nhds _ pr
    have agree:=physical_germ p (ht.mono (fun z hz=>sy.derivative z hz)) seed
    have tau : Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      intro t nt
      simpa using nt
    have freq : ∃ᶠ z in 𝓝[≠] (0:ℂ), G z=0 := by
      intro no
      obtain ⟨t,ne,h⟩:=((tau.eventually no).and (agree.filter_mono nhdsWithin_le_nhds)).exists
      have yk : Y (t:ℂ) 0=(p.k t:ℂ) := congrFun h 0
      exact ne (by simpa only [G,H,algebraicResidual,yk] using congrFun vanish t)
    have law : EqOn G (fun _=>0) (ball 0 r) := ga.eqOn_of_preconnected_of_frequently_eq
      (fun _ _=>analyticAt_const) (convex_ball (0:ℂ) r).isPreconnected (mem_ball_self pr) freq
    exact fun z hz=>cap z (mem_closedBall.mpr ((mem_ball.mp hz).le.trans rr)) (Y z 0) (law hz)
  obtain ⟨Y,y0,sy⟩:=entire_of_curvature_bound localEx bounded
  have agree:=entire_agrees_physical p (fun z=>sy.derivative z (mem_univ _))
    (s:=0) (by simpa [u] using y0)
  exact ⟨fun z=>Y z 0,fun z=>((analyticAt_pi_iff.mp (sy.analytic z (mem_univ _))) 0).differentiableAt,
    fun t=>congrFun (agree t) 0⟩

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.entire_trace_of_integral

