import SolitonClassification.AlgebraicProfileClassification
import SolitonClassification.EntireIntegralCircle

noncomputable section
open Set Complex Filter
open scoped Topology BigOperators
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open MeromorphicCurvature

private theorem not_straight_germ (c : ClosedUnitFrenetCurve) (a b vx vy t : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s) :
    ¬ (∀ᶠ (s : ℝ) in 𝓝 t, c.k s = 0) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  intro flat
  have germ : (fun s : ℝ => (p.k s:ℂ)) =ᶠ[𝓝 t] (fun _ => 0) :=
    flat.mono (fun s hs => by simp [hk,hs])
  have ac : AnalyticOnNhd ℝ (fun s : ℝ => (p.k s:ℂ)) univ :=
    fun s _ => ComplexStress.physical_real_analytic p (ComplexStress.stress_uniform_existence a b) s
  have glob := ac.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ t) germ
  have zero (s : ℝ) : p.k s = 0 := by simpa using glob (mem_univ s)
  have pos := p.bending_pos_of_period c.period_pos
  simp [PeriodicSupportProfile.bending,zero] at pos

/-- One local analytic velocity germ suffices. Values of the meromorphic
function away from the given real germ need not be prescribed. -/
theorem meromorphic_velocity_germ_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v t : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0 < u^2 + v^2) {f : ℂ → ℂ} (mf : Meromorphic f) (af : AnalyticAt ℂ f (t:ℂ))
    (trace : ∀ᶠ (s : ℝ) in 𝓝 t, f (s:ℂ) = (↑(u*c.tx s+v*c.ty s):ℂ)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  let V := fun s => u*c.tx s + v*c.ty s
  let N := fun s => -u*c.ty s + v*c.tx s
  have dv (s : ℝ) : HasDerivAt V (c.k s * N s) s := by
    apply (((c.dtx s).const_mul u).add ((c.dty s).const_mul v)).congr_deriv
    dsimp [N]
    ring
  have dn (s : ℝ) : HasDerivAt N (-(c.k s) * V s) s := by
    apply (((c.dty s).const_mul (-u)).add ((c.dtx s).const_mul v)).congr_deriv
    dsimp [V]
    ring
  have pyth (s : ℝ) : V s ^ 2 + N s ^ 2 = u^2 + v^2 := by
    calc V s ^ 2 + N s ^ 2 = (u^2+v^2)*(c.tx s^2+c.ty s^2) := by dsimp [V,N]; ring
         _ = _ := by rw [c.unit,mul_one]
  have tr : (fun s : ℝ => f (s:ℂ)) =ᶠ[𝓝 t] (fun s : ℝ => (V s:ℂ)) := trace
  have an : ∀ᶠ (s : ℝ) in 𝓝 t, AnalyticAt ℂ f (s:ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually af.eventually_analyticAt
  have df : ∀ᶠ (s : ℝ) in 𝓝 t, deriv f (s:ℂ) = (↑(c.k s*N s):ℂ) := by
    filter_upwards [an,tr.eventuallyEq_nhds] with s ax eq
    exact (ax.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq eq.symm).unique (dv s).ofReal_comp
  let C := fun z : ℂ => ((u^2+v^2:ℝ):ℂ)-f z^2
  let A : Fin 2 → ℂ → ℂ := ![fun z => -(deriv f z)^2, fun _ => 0]
  have nz : ∃z,AnalyticAt ℂ C z ∧ C z ≠ 0 := by
    by_contra! no
    have normal : N =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [an,tr] with s ax eq
      have zz := no (s:ℂ) (analyticAt_const.sub (ax.pow 2))
      have raw : ((u^2+v^2:ℝ):ℂ) - (V s:ℂ)^2 = 0 := by simpa only [C,eq] using zz
      have zero : u^2+v^2-(V s)^2 = 0 := by exact_mod_cast raw
      nlinarith [pyth s,sq_nonneg (N s)]
    apply c.not_straight_germ a b vx vy t law
    filter_upwards [normal,normal.eventuallyEq_nhds] with s ns ne
    have d0 : -(c.k s)*V s = 0 := ((dn s).congr_of_eventuallyEq ne.symm).unique (hasDerivAt_const s 0)
    have h : V s ≠ 0 := by
      intro vs
      have eq:=pyth s
      rw [vs,ns] at eq
      nlinarith
    exact neg_eq_zero.mp ((mul_eq_zero.mp d0).resolve_right h)
  refine c.meromorphic_polynomial_curvature_circle_or_bernoulli a b vx vy law C A
    (fun z _ => analyticAt_const.meromorphicAt.sub ((mf z).pow 2)) ?_ nz (s:=t) ?_
  · intro i z _
    fin_cases i
    · exact ((mf z).deriv.pow 2).neg
    · exact analyticAt_const.meromorphicAt
  · apply Eventually.frequently
    filter_upwards [tr.filter_mono nhdsWithin_le_nhds,df.filter_mono nhdsWithin_le_nhds] with s vf vd
    simp only [C,A,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,zero_mul,add_zero,vf,vd]
    norm_cast
    linear_combination -(c.k s)^2 * pyth s

/-- For position, the trace need only agree on a real neighborhood of one
arclength. Differentiation gives the velocity germ used above. -/
theorem meromorphic_position_germ_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v t : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0 < u^2+v^2) {g : ℂ → ℂ} (mg : Meromorphic g) (ag : AnalyticAt ℂ g (t:ℂ))
    (trace : ∀ᶠ (s : ℝ) in 𝓝 t, g (s:ℂ) = (↑(u*c.x s+v*c.y s):ℂ)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  apply c.meromorphic_velocity_germ_circle_or_bernoulli a b vx vy u v t law direction mg.deriv ag.deriv
  have tr : (fun s : ℝ => g (s:ℂ)) =ᶠ[𝓝 t] (fun s : ℝ => (↑(u*c.x s+v*c.y s):ℂ)) := trace
  filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually ag.eventually_analyticAt,
    tr.eventuallyEq_nhds] with s ax eq
  exact (ax.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq eq.symm).unique
    (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).ofReal_comp

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.meromorphic_velocity_germ_circle_or_bernoulli
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.meromorphic_position_germ_circle_or_bernoulli
