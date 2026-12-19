import SolitonClassification.Limits.AngularIntegrals
import SolitonClassification.Limits.PeriodicMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Closed elliptic periods, including the circular case -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def ovalMoment (r : ℝ) (j : ℕ) := ∫ x in (0:ℝ)..2*π, ovalWeight r x^j

theorem oval_second (r : ℝ) : ovalMoment r 2 = π*(1+r^2) := by
  unfold ovalMoment
  simp_rw [weight_sq]
  rw [intervalIntegral.integral_add (f:=fun x => cos x^2) (g:=fun x => r^2*sin x^2)
      ((show Continuous (fun x => cos x^2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => r^2*sin x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_cos_sq,integral_sin_sq,sin_zero,sin_two_pi]
  ring

structure EllipseMoments (Y W : ℝ → ℂ) (L : ℝ) (q : ℕ) : Prop where
  positive : 1≤q
  turns : angleFrom W 0 L=q*(2*π)
  length : L=(q:ℝ)/omega0*ovalMoment (ratio Y) 1
  phase : (∫ x in (0:ℝ)..L, radius W x)=(q:ℝ)/omega0*(π*(1+ratio Y^2))
  energy : mass W L=γ*((q:ℝ)/omega0*ovalMoment (ratio Y) 3)

theorem ClosedTrace.ellipse_moments {Y W : ℝ → ℂ} {L : ℝ}
    (a : ClosedTrace Y W L) (h : Ellipse Y W) : ∃ q, EllipseMoments Y W L q := by
  obtain ⟨q,i,e⟩ := a.revolutions h
  refine ⟨q,i,e,?_,?_,?_⟩
  · simpa only [pow_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero,
      ovalMoment] using a.power_integral h e 0
  · rw [←oval_second]
    simpa only [pow_one,ovalMoment] using a.power_integral h e 1
  · have b := a.power_integral h e 2
    simp_rw [radius_sq] at b
    rw [mass,intervalIntegral.integral_const_mul,b]
    rfl

theorem Convergence.closed_ellipse {p : ℕ → Profile} {Y W : ℝ → ℂ} {L : ℝ}
    (a : Convergence (fun n => (p n).slow) Y W) (h : Y 0≠0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    ∃ q, EllipseMoments Y W L q ∧ Tendsto (fun n => (p n).energy) atTop
      (𝓝 (γ*((q:ℝ)/omega0*ovalMoment (ratio Y) 3))) := by
  obtain ⟨q,m⟩ := (Profile.closed_trace a l).ellipse_moments ((Profile.trace a).ellipse h)
  exact ⟨q,m,by rw [←m.energy];exact Profile.energy_limit a l⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.oval_second
#print axioms ClosedSimilarity.Limits.ClosedTrace.ellipse_moments
#print axioms ClosedSimilarity.Limits.Convergence.closed_ellipse
