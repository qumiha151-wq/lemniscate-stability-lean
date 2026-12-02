import SolitonClassification.ContinuationResidualGerms
import SolitonClassification.EntireIntegralCircle

noncomputable section
open Complex Metric Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature ComplexStress

/-- Projection of the ordinary four-component stress equation gives the
fourth-order scalar equation as a germ, including points of zero curvature. -/
theorem scalar_of_stress_germ {a b x:ℂ} {Y:ℂ→State}
    (law:∀ᶠ z in 𝓝 x,HasDerivAt Y (field a b (Y z)) z) :
    ordinaryResidual a b (fun z=>Y z 0)=ᶠ[𝓝 x] fun _=>0 := by
  let k:=fun z=>Y z 0
  let v:=fun z=>Y z 1
  let F:=fun z=>Y z 2
  let h:=fun z=>Y z 3
  let W:=fun z=>F z-k z^3/2
  let J:=fun z=>k z*h z-b-3*k z^2*v z/2
  let K:=fun z=>v z*h z+k z*(a-k z*F z)-
    (6*k z*v z^2+3*k z^2*W z)/2
  have parts (z:ℂ) (d:HasDerivAt Y (field a b (Y z)) z) :
      HasDerivAt k (v z) z ∧ HasDerivAt v (W z) z ∧
      HasDerivAt F (k z*h z-b) z ∧ HasDerivAt h (a-k z*F z) z :=
    ⟨hasDerivAt_pi.mp d 0,hasDerivAt_pi.mp d 1,hasDerivAt_pi.mp d 2,hasDerivAt_pi.mp d 3⟩
  have e₁ : deriv k=ᶠ[𝓝 x] v := law.mono (fun _ d=>(parts _ d).1.deriv)
  have e₂ : deriv v=ᶠ[𝓝 x] W := law.mono (fun _ d=>(parts _ d).2.1.deriv)
  have e₃ : deriv W=ᶠ[𝓝 x] J := by
    filter_upwards [law] with z d
    obtain ⟨dk,_,df,_⟩:=parts z d
    exact ((df.sub ((dk.pow 3).div_const 2)).congr_deriv (by dsimp [J])).deriv
  have e₄ : deriv J=ᶠ[𝓝 x] K := by
    filter_upwards [law] with z d
    obtain ⟨dk,dv,_,dh⟩:=parts z d
    apply HasDerivAt.deriv
    apply ((((dk.mul dh).sub_const b).sub
      ((((dk.pow 2).const_mul 3).mul dv).div_const 2))).congr_deriv
    dsimp [K]
    ring
  have d₂:=e₁.deriv.trans e₂
  have d₃:=d₂.deriv.trans e₃
  have d₄:=d₃.deriv.trans e₄
  filter_upwards [e₁,d₂,d₃,d₄] with z h1 h2 h3 h4
  change ordinaryResidual a b k z=0
  simp only [ordinaryResidual,ordinaryQuadratic,ordinaryQuartic,h1,h2,h3,h4,K,J,W]
  ring

theorem equation_from_real_chart {a b L:ℝ} (p:PeriodicSupportProfile a b L)
    {s:ℝ} {f:ℂ→ℂ} (nf:MeromorphicNFAt f (s:ℂ))
    (init:(fun t:ℝ=>f (t:ℂ))=ᶠ[𝓝 s] fun t=>(p.k t:ℂ)) :
    Vanishes (ordinaryResidual a b f) (s:ℂ) := by
  obtain ⟨d,dp,charts⟩:=stress_uniform_existence a b ‖physicalState p s‖ (norm_nonneg _)
  obtain ⟨Y,atS,sy⟩:=charts s (physicalState p s) le_rfl
  have near : ∀ᶠ z in 𝓝 (s:ℂ),z∈ball (s:ℂ) d := ball_mem_nhds (s:ℂ) dp
  have phys:=physical_germ p (near.mono sy.derivative) atS
  have eqR : (fun t:ℝ=>Y (t:ℂ) 0)=ᶠ[𝓝 s] (fun t=>(p.k t:ℂ)) := phys.mono (fun _ h=>congrFun h 0)
  have matchR := init.trans eqR.symm
  have yn := ((analyticAt_pi_iff.mp (sy.analytic _ (mem_ball_self dp))) 0).meromorphicNFAt
  have eq : f=ᶠ[𝓝 (s:ℂ)] fun z=>Y z 0 := by
    apply (nf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds yn).mp
    apply (nf.meromorphicAt.frequently_eq_iff_eventuallyEq yn.meromorphicAt).mp
    have tr : Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] s) (𝓝[≠] (s:ℂ)) := by
      apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      intro t ht
      exact fun h=>ht (Complex.ofReal_injective h)
    intro no
    obtain ⟨t,hn,hm⟩:=((tr.eventually no).and (matchR.filter_mono nhdsWithin_le_nhds)).exists
    exact hn hm
  exact ((residual_congr a b eq).trans (scalar_of_stress_germ (near.mono sy.derivative))).filter_mono nhdsWithin_le_nhds

end ClosedSimilarity.CurvatureContinuation
