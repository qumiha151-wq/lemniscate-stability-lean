import SolitonClassification.PhysicalSupportSmooth
import SolitonClassification.PhysicalGlobalExistence

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

def stressField (a b : ℝ) (z : RadialTurns.State) : RadialTurns.State :=
  ![z 1,z 2-z 0^3/2,z 0*z 3-b,a-z 0*z 2]
def stress (k H : ℝ→ℝ) (t : ℝ) : RadialTurns.State :=
  ![k t,deriv k t,force k t,H t]

theorem local_stress {k H : ℝ→ℝ} {a b s : ℝ} (hk : ContDiff ℝ ∞ k)
    (num : ∀ᶠ t in 𝓝 s,numerator k b t=k t*H t)
    (dh : ∀ᶠ t in 𝓝 s,HasDerivAt H (supportDerivative k a t) t) :
    ∀ᶠ t in 𝓝 s,HasDerivAt (stress k H) (stressField a b (stress k H t)) t := by
  filter_upwards [num,dh] with t eqn hH
  apply hasDerivAt_pi.mpr
  intro i
  have d₁:=(hk.differentiable (by simp) t).hasDerivAt
  have d₂:=(((contDiff_infty_iff_deriv.mp hk).2).differentiable (by simp) t).hasDerivAt
  have dF:=((force_smooth hk).differentiable (by simp) t).hasDerivAt
  fin_cases i
  · exact d₁
  · change HasDerivAt (deriv k) (force k t-k t^3/2) t
    simpa [force] using d₂
  · change HasDerivAt (force k) (k t*H t-b) t
    apply dF.congr_deriv
    dsimp only [numerator] at eqn
    linarith only [eqn]
  · exact hH

theorem stress_germ_unique {a b s : ℝ} {G J : ℝ→RadialTurns.State}
    (dG : ∀ᶠ t in 𝓝 s,HasDerivAt G (stressField a b (G t)) t)
    (dJ : ∀ᶠ t in 𝓝 s,HasDerivAt J (stressField a b (J t)) t) (eqn : G s=J s) :
    G=ᶠ[𝓝 s] J := by
  have sm : ContDiff ℝ 1 (stressField a b) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [stressField] <;> fun_prop
  obtain ⟨K,U,hU,hK⟩:=(sm.contDiffAt (x:=G s)).exists_lipschitzOnWith
  have hG : ∀ᶠ t in 𝓝 s,G t∈U := dG.self_of_nhds.continuousAt hU
  have hJ : ∀ᶠ t in 𝓝 s,J t∈U := dJ.self_of_nhds.continuousAt (eqn ▸ hU)
  exact ODE_solution_unique_of_eventually (v:=fun _=>stressField a b) (s:=fun _=>U)
    (Eventually.of_forall fun _=>hK) (dG.and hG) (dJ.and hJ) eqn

theorem physical_stress {a b L s : ℝ} (u : PeriodicSupportProfile a b L) :
    ∀ᶠ t in 𝓝 s,HasDerivAt (stress u.k (profileSupportH u))
      (stressField a b (stress u.k (profileSupportH u) t)) t :=
  local_stress (coordinates_smooth u).1 (Eventually.of_forall (numerator_eq_of_profile u))
    (Eventually.of_forall (profileSupportH_hasDerivAt u))

theorem realizes_at (a b s : ℝ) (z : RadialTurns.State) :
    ∃u : PeriodicSupportProfile a b 0,RadialTurns.state u s=z := by
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes a b z
  let u : PeriodicSupportProfile a b 0 :=
    { k:=fun t=>v.k (t+ -s), v:=fun t=>v.v (t+ -s)
      p:=fun t=>v.p (t+ -s), q:=fun t=>v.q (t+ -s)
      dk:=fun t=>(v.dk (t+ -s)).comp_add_const t (-s)
      dv:=fun t=>(v.dv (t+ -s)).comp_add_const t (-s)
      dp:=fun t=>(v.dp (t+ -s)).comp_add_const t (-s)
      dq:=fun t=>(v.dq (t+ -s)).comp_add_const t (-s)
      periodic_k:=fun _=>by simp, periodic_v:=fun _=>by simp
      periodic_p:=fun _=>by simp, periodic_q:=fun _=>by simp }
  exact ⟨u,by simpa only [u,RadialTurns.state,add_neg_cancel] using hv⟩

theorem realizes_stress (a b s K v F H : ℝ) (pos : 0<a) :
    ∃u : PeriodicSupportProfile a b 0,
      stress u.k (profileSupportH u) s= ![K,v,F,H] := by
  let D:=a^2+b^2
  have nz : D≠0 := by dsimp [D]; positivity
  obtain ⟨u,eqn⟩:=realizes_at a b s ![K,v,(-a*F-b*H)/D,(-b*F+a*H)/D]
  have k₀ : u.k s=K := congrFun eqn 0
  have v₀ : u.v s=v := congrFun eqn 1
  have p₀ : u.p s=(-a*F-b*H)/D := congrFun eqn 2
  have q₀ : u.q s=(-b*F+a*H)/D := congrFun eqn 3
  refine ⟨u,?_⟩
  funext i
  fin_cases i
  · exact k₀
  · exact (u.dk s).deriv.trans v₀
  · change force u.k s=F
    rw [force_eq_profileForce]
    dsimp only [PeriodicSupportProfile.force]
    rw [p₀,q₀]
    field_simp
    dsimp only [D]
    ring
  · change a*u.q s-b*u.p s=H
    rw [p₀,q₀]
    field_simp
    dsimp only [D]
    ring

#print axioms realizes_stress
end ClosedSimilarity.IntrinsicRecognition
