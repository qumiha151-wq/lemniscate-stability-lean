import SolitonClassification.SquareStressReconstruction
import SolitonClassification.EntireIntegralCircle
import SolitonClassification.ContinuationRealTrace
import SolitonClassification.CountableCurvatureClassification

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ComplexStress
open MeromorphicCurvature CurvatureContinuation

private theorem trace_from_normal_axis {f:ℂ→ℂ} (nf:∀s:ℝ,MeromorphicNFAt f (s:ℂ)) {k:ℝ→ℝ}
    (ak:∀s,AnalyticAt ℝ k s) {t₀:ℝ}
    (initial:(fun t:ℝ=>f (t:ℂ))=ᶠ[𝓝 t₀] fun t=>(k t:ℂ)) :
    (∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) ∧ ∀s:ℝ,f (s:ℂ)=(k s:ℂ) := by
  let F (t:ℝ) := f (t:ℂ)
  let K (t:ℝ) := (k t:ℂ)
  have castA (s:ℝ) : AnalyticAt ℝ ((↑):ℝ→ℂ) s := Complex.ofRealCLM.analyticAt s
  have mf (s:ℝ) : MeromorphicAt F s :=
    (nf s).meromorphicAt.comp_analyticAt (g:=((↑):ℝ→ℂ)) (castA s)
  have kt (s:ℝ) : AnalyticAt ℝ K s := (castA (k s)).comp (ak s)
  have md : MeromorphicOn (fun t=>F t-K t) univ := fun s _=>(mf s).sub (kt s).meromorphicAt
  have m0 : meromorphicOrderAt (fun t=>F t-K t) t₀=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((initial.filter_mono nhdsWithin_le_nhds).mono
      (fun _ e=>sub_eq_zero.mpr e))
  have matchAt (s:ℝ) : F=ᶠ[𝓝[≠] s] K := by
    have top : meromorphicOrderAt (fun t=>F t-K t) s=⊤ := by
      by_contra ne
      exact (md.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ s)
        (mem_univ t₀) ne) m0
    exact (meromorphicOrderAt_eq_top_iff.mp top).mono (fun _ e=>sub_eq_zero.mp e)
  have reg (s:ℝ) : AnalyticAt ℂ f (s:ℂ) := by
    apply (nf s).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_contra! neg
    have infinite := (tendsto_cobounded_of_meromorphicOrderAt_neg neg).comp (real_axis_punctured s)
    have finite : Tendsto F (𝓝[≠] s) (𝓝 (K s)) := (kt s).continuousAt.continuousWithinAt.tendsto.congr' (matchAt s).symm
    exact (not_tendsto_atTop_of_tendsto_nhds finite.norm)
      ((tendsto_norm_atTop_iff_cobounded).mpr infinite)
  refine ⟨reg,fun s=>?_⟩
  have cf : ContinuousAt F s := (reg s).continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact ((cf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (kt s).continuousAt).mp (matchAt s)).eq_of_nhds

private theorem local_square_recovery {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (nb : b≠0) {g : ℂ→ℂ} {s : ℝ} (ag : AnalyticAt ℂ g (s:ℂ))
    (rep : ∀t : ℝ,g (t:ℂ)=((p.k t^2:ℝ):ℂ))
    (nk : p.k s≠0) (nv : p.v s≠0) :
    AnalyticAt ℂ (squareRecover a b g) (s:ℂ) ∧
      (fun t:ℝ=>squareRecover a b g (t:ℂ))=ᶠ[𝓝 s] fun t=>(p.k t:ℂ) := by
  obtain ⟨d,dp,charts⟩:=stress_uniform_existence a b ‖physicalState p s‖ (norm_nonneg _)
  obtain ⟨Y,hY,sol⟩:=charts s (physicalState p s) le_rfl
  have near : ∀ᶠ z in 𝓝 (s:ℂ), z∈ball (s:ℂ) d := ball_mem_nhds _ dp
  have der:=near.mono (fun z hz=>sol.derivative z hz)
  have coords (i : Fin 4) := der.mono (fun z hz=>(hasDerivAt_pi.mp hz) i)
  let K:=fun z=>Y z 0
  let V:=fun z=>Y z 1
  have ak : AnalyticAt ℂ K (s:ℂ) := (analyticAt_pi_iff.mp (sol.analytic (s:ℂ) (mem_ball_self dp))) 0
  have realK : (fun t:ℝ=>K (t:ℂ))=ᶠ[𝓝 s] fun t=>(p.k t:ℂ) :=
    (physical_germ p der hY).mono (fun _ h=>congrFun h 0)
  have germ : g=ᶠ[𝓝 (s:ℂ)] fun z=>K z^2 := by
    apply (ag.frequently_eq_iff_eventually_eq (ak.pow 2)).mp
    by_contra! no
    obtain ⟨t,hne,eq⟩:=(((real_axis_punctured s).eventually no).and
      (realK.filter_mono nhdsWithin_le_nhds)).exists
    apply hne
    change g (t:ℂ)=(K (t:ℂ))^2
    change K (t:ℂ)=(p.k t:ℂ) at eq
    rw [eq,rep]
    exact Complex.ofReal_pow _ _
  have kn : K (s:ℂ)≠0 := by dsimp [K];rw [hY];change (p.k s:ℂ)≠0;exact_mod_cast nk
  have vn : V (s:ℂ)≠0 := by dsimp [V];rw [hY];change (p.v s:ℂ)≠0;exact_mod_cast nv
  have same : squareRecover a b g=ᶠ[𝓝 (s:ℂ)] K :=
    squareRecover_germ (by exact_mod_cast nb) kn vn (coords 0) (coords 1) (coords 2) (coords 3) germ
  have pull : (fun t:ℝ=>squareRecover a b g (t:ℂ))=ᶠ[𝓝 s] fun t:ℝ=>K (t:ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually same
  exact ⟨(analyticAt_congr same).mpr ak,pull.trans realK⟩

private theorem trace_on_domain {a b L : ℝ} (p : PeriodicSupportProfile a b L) (nb : b≠0)
    {U : Set ℂ} (axis : ∀s : ℝ,(s:ℂ)∈U) {g : ℂ→ℂ} (mg : MeromorphicOn g U)
    (ag : ∀t : ℝ,AnalyticAt ℂ g (t:ℂ)) (rep : ∀t : ℝ,g (t:ℂ)=((p.k t^2:ℝ):ℂ))
    {s : ℝ} (nk : p.k s≠0) (nv : p.v s≠0) :
    ∃f:ℂ→ℂ,MeromorphicOn f U ∧ (∀t : ℝ,AnalyticAt ℂ f (t:ℂ)) ∧ ∀t : ℝ,f (t:ℂ)=(p.k t:ℂ) := by
  obtain ⟨ak,realK⟩:=local_square_recovery p nb (ag s) rep nk nv
  let f:=squareRecover a b g
  let f₀:=toMeromorphicNFOn f U
  have mf : MeromorphicOn f U := fun z hz=>squareRecover_meromorphic _ _ (mg z hz)
  have nf : MeromorphicNFOn f₀ U := meromorphicNFOn_toMeromorphicNFOn f U
  have normGerm : f₀=ᶠ[𝓝 (s:ℂ)] f :=
    ((nf (axis s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ak.meromorphicNFAt).mp
      (mf.toMeromorphicNFOn_eq_self_on_nhdsNE (axis s))
  have phys (t : ℝ) : AnalyticAt ℝ p.k t :=
    (Complex.reCLM.analyticAt (p.k t:ℂ)).comp (f:=fun u:ℝ=>(p.k u:ℂ))
      (physical_real_analytic p (stress_uniform_existence a b) t)
  have pull : (fun t:ℝ=>f₀ (t:ℂ))=ᶠ[𝓝 s] (fun t:ℝ=>f (t:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually normGerm
  obtain ⟨an,eq⟩:=trace_from_normal_axis (fun t=>nf (axis t)) phys (pull.trans realK)
  exact ⟨f₀,nf.meromorphicOn,an,eq⟩

private theorem regular_or_constant {a b L : ℝ} (p : PeriodicSupportProfile a b L) :
    (∃s,p.k s≠0 ∧ p.v s≠0) ∨ (∀t,p.k t=p.k 0) := by
  by_cases reg : ∃s,p.k s≠0 ∧ p.v s≠0
  · exact Or.inl reg
  have flat (s : ℝ) : p.v s=0 := by
    by_contra nv
    have near := (p.dv s).continuousAt.eventually_ne nv
    have kzero : p.k =ᶠ[𝓝 s] fun _=>0 := near.mono (fun t vt=>by
      by_contra kt
      exact reg ⟨t,kt,vt⟩)
    have ds : deriv p.k s=0 := kzero.deriv_eq.trans (deriv_const ..)
    exact nv ((p.dk s).deriv.symm.trans ds)
  exact Or.inr (fun t=>
    is_const_of_deriv_eq_zero (fun s=>(p.dk s).differentiableAt)
      (fun s=>(p.dk s).deriv.trans (flat s)) t 0)

theorem rotating_square_trace {a b L : ℝ} (p : PeriodicSupportProfile a b L) (nb : b≠0)
    (sq : GlobalMeromorphicTrace (fun t=>p.k t^2)) : GlobalMeromorphicTrace p.k := by
  obtain ⟨g,mg,ag,rep⟩:=sq
  obtain ⟨s,ks,vs⟩|eq:=regular_or_constant p
  · obtain ⟨f,m,r,v⟩:=trace_on_domain p nb (U:=univ) (fun _=>mem_univ _) mg.meromorphicOn ag rep ks vs
    exact ⟨f,fun z=>m z (mem_univ z),r,v⟩
  · exact ⟨fun _=>(p.k 0:ℂ),fun _=>analyticAt_const.meromorphicAt,fun _=>analyticAt_const,
      fun t=>by rw [eq t]⟩

theorem rotating_square_countable_trace {a b L : ℝ} (p : PeriodicSupportProfile a b L) (nb : b≠0)
    (sq : CountableExceptionalTrace (fun t=>p.k t^2)) : CountableExceptionalTrace p.k := by
  obtain ⟨S,g,cl,sc,axis,mg,ag,rep⟩:=sq
  obtain ⟨s,ks,vs⟩|eq:=regular_or_constant p
  · obtain ⟨f,m,r,v⟩:=trace_on_domain p nb (U:=Sᶜ) axis mg ag rep ks vs
    exact ⟨S,f,cl,sc,axis,m,r,v⟩
  · exact ⟨S,fun _=>(p.k 0:ℂ),cl,sc,axis,fun _ _=>analyticAt_const.meromorphicAt,
      fun _=>analyticAt_const,fun t=>by rw [eq t]⟩

end ClosedSimilarity.ComplexStress
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open MeromorphicCurvature

/-- A genuinely rotating closed similarity immersion whose squared signed
curvature is single-valued meromorphic in complex arclength is a covered circle. -/
theorem rotating_square_curvature_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (nb : b≠0) (sq : GlobalMeromorphicTrace (fun t=>c.k t^2)) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have sqp : GlobalMeromorphicTrace (fun t=>p.k t^2) := by rw [hk];exact sq
  have h:=ComplexStress.rotating_square_trace p nb sqp
  rw [hk] at h
  exact (c.meromorphic_curvature_circle_or_bernoulli a b vx vy law h).resolve_right (fun hb=>nb hb.1)

theorem rotating_square_countable_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (nb : b≠0) (sq : CountableExceptionalTrace (fun t=>c.k t^2)) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have sqp : CountableExceptionalTrace (fun t=>p.k t^2) := by rw [hk];exact sq
  have h:=ComplexStress.rotating_square_countable_trace p nb sqp
  rw [hk] at h
  exact (c.countable_exceptional_circle_or_bernoulli a b vx vy law h).resolve_right (fun hb=>nb hb.1)


end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.rotating_square_curvature_circle
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.rotating_square_countable_circle

