import SolitonClassification.EntireIntegralCircle

noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

structure PolynomialRelation (k : ℝ→ℝ) where
  degree : ℕ
  positive : 0<degree
  leading : ℂ→ℂ
  lower : Fin degree→ℂ→ℂ
  leading_analytic : ∀z,AnalyticAt ℂ leading z
  lower_analytic : ∀i z,AnalyticAt ℂ (lower i) z
  trace : ∀s : ℝ,leading (s:ℂ)*(k s:ℂ)^degree+∑i,lower i (s:ℂ)*(k s:ℂ)^(i:ℕ)=0

def PolynomialRelation.value {k : ℝ→ℝ} (P : PolynomialRelation k) (z u : ℂ) :=
  P.leading z*u^P.degree+∑i,P.lower i z*u^(i:ℕ)

/-- An entire-coefficient relation with nonzero leading coefficient at one
point bounds every root in some neighborhood of that point. -/
theorem PolynomialRelation.bound_near {k : ℝ→ℝ} (P : PolynomialRelation k) {x : ℂ}
    (nx : P.leading x≠0) : ∃B : ℝ,0≤B ∧ ∀ᶠ z in 𝓝 x,∀u : ℂ,P.value z u=0 → ‖u‖≤B := by
  let F:=fun z=>max 1 (∑i,‖P.lower i z / P.leading z‖)
  have ac := (P.leading_analytic x).continuousAt
  have fc : ContinuousAt F x := by
    apply continuousAt_const.max
    exact tendsto_finsetSum Finset.univ (fun i _=>(((P.lower_analytic i x).continuousAt).div ac nx).norm.tendsto)
  refine ⟨F x+1,by dsimp [F];positivity,?_⟩
  filter_upwards [ac.eventually_ne nx,fc.eventually_lt_const (lt_add_one (F x))] with z nz le
  intro u zero
  apply le_trans _ le.le
  apply monic_root_bound P.positive (fun i=>P.lower i z/P.leading z)
  apply (mul_right_inj' nz).mp
  rw [mul_zero,mul_add,Finset.mul_sum]
  convert zero using 2
  unfold PolynomialRelation.value
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

def PolynomialRelationsCover (k : ℝ→ℝ) : Prop := ∀z,∃P : PolynomialRelation k,P.leading z≠0

theorem compact_cover_bound {k : ℝ→ℝ} (cover : PolynomialRelationsCover k) {R : ℝ} :
    ∃B : ℝ,∀z∈closedBall (0:ℂ) R,∀u : ℂ,(∀P : PolynomialRelation k,P.value z u=0) → ‖u‖≤B := by
  classical
  choose P hp using cover
  choose B bp cap using fun x=>(P x).bound_near (hp x)
  let V:=fun x:ℂ=>{z : ℂ | ∀u : ℂ,(P x).value z u=0 → ‖u‖≤B x}
  obtain ⟨T,_,sub⟩:=(isCompact_closedBall (0:ℂ) R).elim_nhds_subcover V (fun x _=>cap x)
  refine ⟨∑x∈T,B x,?_⟩
  intro z hz u zero
  obtain ⟨x,hx⟩:=Set.mem_iUnion.mp (sub hz)
  obtain ⟨xt,hv⟩:=Set.mem_iUnion.mp hx
  exact (hv u (zero (P x))).trans (Finset.single_le_sum (fun y _=>bp y) xt)

theorem relation_on_disk {a b L : ℝ} (p : PeriodicSupportProfile a b L) (P : PolynomialRelation p.k)
    {r : ℝ} (pr : 0<r) {Y : ℂ→State} (init : Y 0=physicalState p 0)
    (sy : Solves a b Y (ball 0 r)) : ∀z∈ball (0:ℂ) r,P.value z (Y z 0)=0 := by
  let G:=fun z=>P.value z (Y z 0)
  have ga : AnalyticOnNhd ℂ G (ball 0 r) := by
    intro z hz
    have kreg:=analyticAt_pi_iff.mp (sy.analytic z hz) (0 : Fin 4)
    have lc:=P.leading_analytic z
    have cc:=fun i=>P.lower_analytic i z
    dsimp [G,PolynomialRelation.value]
    fun_prop (disch := assumption)
  have seed : Y ((0:ℝ):ℂ)=physicalState p 0 := by simpa using init
  have ht : ∀ᶠ z in 𝓝 ((0:ℝ):ℂ), z∈ball (0:ℂ) r := by rw [ofReal_zero];exact ball_mem_nhds _ pr
  have agree:=physical_germ p (ht.mono (fun z hz=>sy.derivative z hz)) seed
  have tau : Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro t nt
    simpa using nt
  have freq : ∃ᶠ z in 𝓝[≠] (0:ℂ), G z=0 := by
    intro no
    obtain ⟨t,ne,h⟩:=((tau.eventually no).and (agree.filter_mono nhdsWithin_le_nhds)).exists
    have yk : Y (t:ℂ) 0=(p.k t:ℂ) := congrFun h 0
    exact ne (by simpa only [G,PolynomialRelation.value,yk] using P.trace t)
  exact fun z hz=>ga.eqOn_of_preconnected_of_frequently_eq (fun _ _=>analyticAt_const)
    (convex_ball (0:ℂ) r).isPreconnected (mem_ball_self pr) freq hz

theorem covered_coefficient_circle {a b L : ℝ} (p : PeriodicSupportProfile a b L) (hL : 0<L)
    (cover : PolynomialRelationsCover p.k) : ∃K : ℝ,K≠0 ∧ ∀s,p.k s=K := by
  obtain ⟨Y,init,sy⟩:=entire_of_curvature_bound (u:=physicalState p 0) (stress_uniform_existence a b)
    (fun R _=>by
      obtain ⟨B,cb⟩:=compact_cover_bound (R:=R) cover
      exact ⟨B,fun r pr rr Z z0 sz z hz=>cb z (mem_closedBall.mpr ((mem_ball.mp hz).le.trans rr))
        (Z z 0) (fun P=>relation_on_disk p P pr z0 sz z hz)⟩)
  have full:=entire_agrees_physical p (fun z=>sy.derivative z (mem_univ _)) (s:=0) (by simpa using init)
  exact MeromorphicCurvature.entire_profile_constant p hL (f:=fun z=>Y z 0)
    (fun z=>((analyticAt_pi_iff.mp (sy.analytic z (mem_univ _))) 0).differentiableAt)
    (fun t=>congrFun (full t) 0)

end ClosedSimilarity.ComplexStress

