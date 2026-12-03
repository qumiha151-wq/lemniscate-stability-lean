import SolitonClassification.StressGermAnchors
import SolitonClassification.EntireIntegralCircle

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem realizes_general_stress (a b s K v F H : ℝ) :
    ∃Y : ℝ→RadialTurns.State,Y s= ![K,v,F,H] ∧
      ∀t,HasDerivAt Y (stressField a b (Y t)) t := by
  by_cases den : a^2+b^2=0
  · have aa : a=0 := by nlinarith only [den,sq_nonneg a,sq_nonneg b]
    have bb : b=0 := by nlinarith only [den,sq_nonneg a,sq_nonneg b]
    subst a
    subst b
    obtain ⟨G,⟨init,ode⟩,_⟩:=GlobalSupport.exists_unique_solution 0 ![K,v,-F,H]
    let Y:=fun t : ℝ=> ![G (t+ -s) 0,G (t+ -s) 1,-G (t+ -s) 2,G (t+ -s) 3]
    refine ⟨Y,by simp [Y,init],?_⟩
    intro t
    have d (i : Fin 4) :=
      (hasDerivAt_pi.mp (ode (t+ -s)) i).comp_add_const t (-s)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact d 0
    · apply (d 1).congr_deriv
      dsimp [Y,stressField,GlobalSupport.rhs]
      ring
    · apply (d 2).neg.congr_deriv
      dsimp [Y,stressField,GlobalSupport.rhs]
      ring
    · apply (d 3).congr_deriv
      dsimp [Y,stressField,GlobalSupport.rhs]
      ring
  · let D:=a^2+b^2
    obtain ⟨u,eqn⟩:=realizes_at a b s ![K,v,(-a*F-b*H)/D,(-b*F+a*H)/D]
    have k₀ : u.k s=K := congrFun eqn 0
    have v₀ : u.v s=v := congrFun eqn 1
    have p₀ : u.p s=(-a*F-b*H)/D := congrFun eqn 2
    have q₀ : u.q s=(-b*F+a*H)/D := congrFun eqn 3
    refine ⟨stress u.k (profileSupportH u),?_,fun t=>(physical_stress (s:=t) u).self_of_nhds⟩
    funext i
    fin_cases i
    · exact k₀
    · exact (u.dk s).deriv.trans v₀
    · change force u.k s=F
      rw [force_eq_profileForce]
      dsimp only [PeriodicSupportProfile.force]
      rw [p₀,q₀]
      dsimp only [D]
      field_simp
      ring
    · change a*u.q s-b*u.p s=H
      rw [p₀,q₀]
      dsimp only [D]
      field_simp
      ring

theorem general_stress_analytic {a b : ℝ} {Y : ℝ→RadialTurns.State}
    (ode : ∀t,HasDerivAt Y (stressField a b (Y t)) t) (i : Fin 4) :
    AnalyticOnNhd ℝ (fun t=>Y t i) univ := by
  let Z:=fun t (j : Fin 4)=>(Y t j : ℂ)
  have dz (t) : HasDerivAt Z (ComplexStress.field a b (Z t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    have d := (hasDerivAt_pi.mp (ode t) j).ofReal_comp
    fin_cases j <;> apply d.congr_deriv <;>
      simp [stressField,ComplexStress.field,Z]
  intro s _
  have ex:=ComplexStress.stress_uniform_existence a b
  obtain ⟨r,rp,charts⟩:=ex ‖Z s‖ (norm_nonneg _)
  obtain ⟨S,init,sol⟩:=charts s (Z s) le_rfl
  have near : ∀ᶠ z in 𝓝 (s:ℂ),z∈ball (s:ℂ) r:=ball_mem_nhds _ rp
  have ag:=ComplexStress.real_germ_unique
    ((Complex.continuous_ofReal.continuousAt.tendsto.eventually near).mono
      (fun z hz=>ComplexStress.real_restriction_deriv (sol.derivative z hz)))
    (Eventually.of_forall dz) init
  have same : (fun t : ℝ=>S (t:ℂ) i)=ᶠ[𝓝 s] fun t=>(Y t i:ℂ) := ag.mono fun _ h=>congrFun h i
  have az : AnalyticAt ℂ (fun z=>S z i) (s:ℂ) :=
    (analyticAt_pi_iff.mp (sol.analytic _ (mem_ball_self rp))) i
  have complexCurve:=(analyticAt_congr same).mp (az.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
  exact AnalyticAt.comp (f:=fun t : ℝ=>(Y t i:ℂ)) (x:=s)
    (Complex.reCLM.analyticAt (Y s i:ℂ)) complexCurve

#print axioms realizes_general_stress
#print axioms general_stress_analytic
end ClosedSimilarity.IntrinsicRecognition
