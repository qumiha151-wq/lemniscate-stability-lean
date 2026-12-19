import SolitonClassification.Limits.PartialPower
import SolitonClassification.Limits.SupportHeading
import SolitonClassification.Limits.InflectionMoments

/-! # Measured limits on every bounded rotating support interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure RotatedMoments (Y W : ℝ → ℂ) (L q : ℝ) : Prop where
  length : L=q/omega0*ovalMoment (ratio Y) 1
  inflections : frequency W 0 L=2*q*(1+ratio Y^2)*kappaStar
  energy : γ*(∫ x in (0:ℝ)..L, ‖W x‖)=γ*(q/omega0*ovalMoment (ratio Y) 3)

theorem Trace.rotated {Y W : ℝ → ℂ} (a : Trace Y W) {L : ℝ} (e : Ellipse Y W)
    (h : ratio Y=1 ∨ ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*π) :
    RotatedMoments Y W L (angleFrom W 0 L/(2*π)) := by
  constructor
  · simpa only [pow_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero]
      using a.partial_power e h 0
  · have k := a.partial_power e h 1
    simp only [pow_one,show (1:ℕ)+1=2 by decide,oval_second] at k
    rw [frequency,k,←kappa_value];ring
  have k := a.partial_power e h 2
  simp_rw [radius_sq] at k
  exact congrArg (γ*·) k

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem rotated_limits {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) (z : ∀ n x, 0<(p n).slow.w x) :
    let q := angleFrom W 0 L/(2*π)
    Tendsto (fun n => |(p n).totalTurn (u n)|/(2*π)) atTop (𝓝 q) ∧
    L=q/omega0*ovalMoment (ratio Y) 1 ∧
    ArcLimits p (fun _ => 0) u (2*q*(1+ratio Y^2)*kappaStar) ∧
    Tendsto (fun n => (p n).arcBending 0 (u n)/(p n).A^3) atTop
      (𝓝 (γ*(q/omega0*ovalMoment (ratio Y) 3))) := by
  have m := (Profile.trace a).rotated e (a.support_class e l h)
  have r : ∀ᶠ n in atTop, 0≤u n := Eventually.of_forall fun n => (h n).positive.le
  refine ⟨?_,m.length,?_,?_⟩
  · obtain ⟨σ,i,j⟩ := a.support_heading e l h z
    have t := e.2.2.2.2.1.monotone (ge_of_tendsto l r)
    rw [angle_self] at t
    have k := j.abs.div_const (2*π)
    rw [abs_mul,abs_of_nonneg t,show |σ|=1 by rcases i with rfl|rfl <;> simp,one_mul] at k
    exact k
  · rw [←m.inflections]
    exact a.measured tendsto_const_nhds l r
  rw [←m.energy];exact a.bending_limit tendsto_const_nhds l r

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.rotated_limits
