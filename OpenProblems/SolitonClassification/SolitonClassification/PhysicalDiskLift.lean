import SolitonClassification.EntireIntegralCircle
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
open Complex Metric Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

/-- A holomorphic curvature disk meeting the physical trace lifts, with its
original curvature derivative and stress, through all interior curvature
zeros. The complex turning angle is normalized at the real center. -/
theorem physical_disk_lift {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (t : ℝ) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (af : AnalyticOnNhd ℂ f (ball (t:ℂ) R))
    (tr : ∀ᶠ (s:ℝ) in 𝓝 t, f (s:ℂ) = (p.k s:ℂ)) :
    ∃ (Y : ℂ → State) (θ : ℂ → ℂ), Solves a b Y (ball (t:ℂ) R) ∧
      (∀ z ∈ ball (t:ℂ) R, Y z 0 = f z) ∧ θ (t:ℂ) = 0 ∧
      (∀ z ∈ ball (t:ℂ) R, HasDerivAt θ (f z) z) := by
  let D := ball (t:ℂ) R
  have ht : (t:ℂ) ∈ D := mem_ball_self hR
  let V := deriv f
  let F := fun z => deriv V z + f z ^ 3 / 2
  have av : AnalyticOnNhd ℂ V D := fun z hz => (af z hz).deriv
  have aF : AnalyticOnNhd ℂ F D := fun z hz =>
    ((av z hz).deriv).add (((af z hz).pow 3).div_const)
  let J := fun z => (a:ℂ) - f z * F z
  have aj : AnalyticOnNhd ℂ J D := fun z hz => analyticAt_const.sub ((af z hz).mul (aF z hz))
  obtain ⟨H,initH,dH⟩ := aj.differentiableOn.isExactOn_ball.with_val_at (t:ℂ) (physicalState p t 3)
  obtain ⟨θ,initθ,dθ⟩ := af.differentiableOn.isExactOn_ball.with_val_at (t:ℂ) 0
  have aH : AnalyticOnNhd ℂ H D := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
      (isOpen_ball.eventually_mem hz).mono (fun w hw => (dH w hw).differentiableAt)
  obtain ⟨r,hr,chart⟩ := stress_uniform_existence a b ‖physicalState p t‖ (norm_nonneg _)
  obtain ⟨Z,initial,sol⟩ := chart (t:ℂ) (physicalState p t) le_rfl
  let U := D ∩ ball (t:ℂ) r
  have base : (t:ℂ) ∈ U := ⟨ht,mem_ball_self hr⟩
  have op : IsOpen U := isOpen_ball.inter isOpen_ball
  have conn : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have dz (w : ℂ) (hw : w ∈ U) (i : Fin 4) :
      HasDerivAt (fun z => Z z i) (field a b (Z w) i) w :=
    hasDerivAt_pi.mp (sol.derivative w hw.2) i
  have realZ := physical_germ p ((isOpen_ball.eventually_mem (mem_ball_self (x:=(t:ℂ)) hr)).mono
    (fun w hw => sol.derivative w hw)) initial
  have lim : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro s hs
    simpa using hs
  have freq : ∃ᶠ z in 𝓝[≠] (t:ℂ), f z = Z z 0 := by
    intro no
    obtain ⟨s,ne,hs,hs'⟩ := ((lim.eventually no).and ((tr.and realZ).filter_mono nhdsWithin_le_nhds)).exists
    exact ne (hs.trans (congrFun hs' 0).symm)
  have kEq : EqOn f (fun z => Z z 0) U :=
    (af.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      (fun z hz => analyticAt_pi_iff.mp (sol.analytic z hz.2) 0) conn base freq
  have vEq : EqOn V (fun z => Z z 1) U := by
    intro z hz
    have e : f =ᶠ[𝓝 z] fun w => Z w 0 := (op.eventually_mem hz).mono (fun w hw => kEq hw)
    exact e.deriv_eq.trans (dz z hz 0).deriv
  have fEq : EqOn F (fun z => Z z 2) U := by
    intro z hz
    have e : V =ᶠ[𝓝 z] fun w => Z w 1 := (op.eventually_mem hz).mono (fun w hw => vEq hw)
    have dv := e.deriv_eq.trans (dz z hz 1).deriv
    change deriv V z = Z z 2 - (Z z 0)^3 / 2 at dv
    simp [F,dv,kEq hz]
  have hEq : EqOn H (fun z => Z z 3) U := by
    apply op.eqOn_of_deriv_eq conn (aH.differentiableOn.mono inter_subset_left)
      (fun z hz => (dz z hz 3).differentiableAt.differentiableWithinAt) _ base
      (initH.trans (congrFun initial 3).symm)
    intro z hz
    rw [(dH z hz.1).deriv,(dz z hz 3).deriv]
    simp only [J,kEq hz,fEq hz,field_three]
  have dF : EqOn (deriv F) (fun z => f z * H z - (b:ℂ)) D := by
    have adF : AnalyticOnNhd ℂ (deriv F) D := fun z hz => (aF z hz).deriv
    apply adF.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => ((af z hz).mul (aH z hz)).sub analyticAt_const) (convex_ball _ _).isPreconnected ht
    filter_upwards [op.mem_nhds base] with z hz
    have near : F =ᶠ[𝓝 z] fun w => Z w 2 := (op.eventually_mem hz).mono (fun w hw => fEq hw)
    change deriv F z = f z * H z - (b:ℂ)
    rw [near.deriv_eq,(dz z hz 2).deriv,kEq hz,hEq hz]
    rfl
  let Y : ℂ → State := fun z => ![f z,V z,F z,H z]
  have ode (z : ℂ) (hz : z ∈ D) : HasDerivAt Y (field a b (Y z)) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (af z hz).differentiableAt.hasDerivAt
    · apply (av z hz).differentiableAt.hasDerivAt.congr_deriv
      change deriv V z = (deriv V z + f z ^ 3 / 2) - f z ^ 3 / 2
      ring
    · exact (aF z hz).differentiableAt.hasDerivAt.congr_deriv (dF hz)
    · exact dH z hz
  exact ⟨Y,θ,⟨fun z hz => Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((isOpen_ball.eventually_mem hz).mono (fun w hw => (ode w hw).differentiableAt)),ode⟩,
    fun _ _ => rfl,initθ,dθ⟩

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.physical_disk_lift
