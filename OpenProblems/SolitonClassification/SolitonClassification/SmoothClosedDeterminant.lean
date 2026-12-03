import SolitonClassification.GeneralStressContinuation
import SolitonClassification.PeriodicRegularAnchor

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem scalar_fit_of_regular_wronskian {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {s : ℝ}
    (reg : minor (firstColumn k) (deriv k) s≠0)
    (W : ∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0) :
    ∃a b : ℝ,ScalarEquation k a b := by
  have df : ContDiff ℝ ∞ (firstColumn k):=hk.pow 2
  have dg:=(contDiff_infty_iff_deriv.mp hk).2
  have det : rowMinor (firstColumn k) (deriv k) 0 1 s≠0 := by
    simpa only [rowMinor,iteratedDeriv_zero,iteratedDeriv_one,minor] using reg
  obtain ⟨a,b,localFit⟩:=independent_rows_fit df dg (load_smooth hk) W det
  have kn : k s≠0 := by
    intro z
    have sq : deriv (firstColumn k) s=(2:ℝ)*k s^(2-1)*deriv k s :=
      ((hk.differentiable (by simp) s).hasDerivAt.pow 2).deriv
    exact reg (by simp [minor,sq,firstColumn,z])
  obtain ⟨u,ek⟩:=general_anchor_reference hk kn localFit
  have anchor : minor (firstColumn u.q) (deriv u.q) s≠0 := by
    intro z
    have sq : firstColumn k=ᶠ[𝓝 s] firstColumn u.q :=
      ek.mono fun _ h=>congrArg (fun v : ℝ=>v^2) h
    apply reg
    unfold minor at *
    rw [sq.self_of_nhds,sq.deriv.self_of_nhds,ek.deriv.self_of_nhds,ek.deriv.deriv.self_of_nhds]
    exact z
  have cl:=general_agreement_closed hk u anchor W
  have op : IsOpen (agreement k u.q) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (show k=ᶠ[𝓝 t] u.q from ht).eventually_nhds
  have all:=(show IsClopen (agreement k u.q) from ⟨cl,op⟩).eq_univ ⟨s,ek⟩
  have eqn : k=u.q := by
    funext t
    have eg : t∈agreement k u.q:=all.symm ▸ mem_univ t
    exact (show k=ᶠ[𝓝 t] u.q from eg).self_of_nhds
  exact ⟨a,b,eqn.symm ▸ u.scalar⟩

theorem wronskian_of_scalar_fit {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {a b : ℝ}
    (fit : ScalarEquation k a b) (s : ℝ) :
    wronskian (firstColumn k) (deriv k) (curvatureLoad k) s=0 := by
  have df : ContDiff ℝ ∞ (firstColumn k):=hk.pow 2
  have dg:=(contDiff_infty_iff_deriv.mp hk).2
  have law : curvatureLoad k=ᶠ[𝓝 s] fun t=>a*(firstColumn k) t+b*deriv k t :=
    Eventually.of_forall fun t=>load_eq (k:=k) (a:=a) (b:=b) (s:=t) (fit t)
  have h₀:=law.self_of_nhds
  have h₁:=linear_derivatives df dg law 1
  simp only [iteratedDeriv_one] at h₁
  have h₂:=linear_derivatives df dg law 2
  simp only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] at h₂
  unfold wronskian minor
  rw [h₀,h₁,h₂]
  ring

theorem smooth_periodic_determinant_iff {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (period : Function.Periodic k L) (pos : 0<L) :
    (∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0) ↔
    ∃a b : ℝ,ScalarEquation k a b := by
  constructor
  · intro W
    by_cases non : ∃x y,k x≠k y
    · obtain ⟨s,reg⟩:=smooth_regular_anchor hk period pos non
      exact scalar_fit_of_regular_wronskian hk reg W
    · push Not at non
      let K:=k 0
      have eqn : k=fun _=>K:=funext fun t=>non t 0
      refine ⟨K^4/2,0,?_⟩
      rw [eqn]
      intro t
      have fc : force (fun _ : ℝ=>K)=fun _=>K^3/2 := by
        funext x
        simp [force,deriv_const']
      unfold numerator supportDerivative
      rw [fc]
      simp [deriv_const']
      ring_nf
      simp
  · rintro ⟨a,b,fit⟩
    exact wronskian_of_scalar_fit hk fit

/-- A single sixth-order equation recognizes every given smooth closed
unit-speed similarity curve, including repeated circles. -/
theorem smooth_closed_position_iff (c : ClosedUnitFrenetCurve) (hk : ContDiff ℝ ∞ c.k) :
    (∀s,wronskian (firstColumn c.k) (deriv c.k) (curvatureLoad c.k) s=0) ↔
    ∃a>0,∃b vx vy : ℝ,∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s := by
  rw [smooth_periodic_determinant_iff hk c.periodic_k c.period_pos]
  constructor
  · rintro ⟨a,b,fit⟩
    have nz : ∃t,c.k t≠0 := by
      by_contra! z
      have ek : c.k=fun _=>0:=funext z
      have ev : c.v=fun _=>0 := by
        funext t
        have d:=(c.dk t).deriv
        rw [ek,deriv_const] at d
        exact d.symm
      apply c.no_stationary
      intro t
      have d:=(c.dv t).deriv
      rw [ev,deriv_const] at d
      simp [ClosedUnitFrenetCurve.force,d.symm,z t]
    exact ⟨a,(positive_of_closed_scalar_fit c hk nz fit).1,b,position_law_of_scalar c hk nz fit⟩
  · rintro ⟨a,_,b,vx,vy,law⟩
    obtain ⟨u,eqn⟩:=c.exists_centered_profile_with_curvature a b vx vy law
    exact ⟨a,b,eqn ▸ scalarEquation_of_periodicSupportProfile u⟩

#print axioms smooth_periodic_determinant_iff
#print axioms smooth_closed_position_iff
end ClosedSimilarity.IntrinsicRecognition
