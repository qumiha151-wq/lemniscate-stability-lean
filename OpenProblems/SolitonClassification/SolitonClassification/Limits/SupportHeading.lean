import SolitonClassification.Limits.ReturningSpin
import SolitonClassification.Limits.LiftConvergence
import SolitonClassification.Limits.AvoidAntipode

/-! # Recover the signed physical rotation over one support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Profile.compare_support (p : Profile) {u : ℝ} (l : p.SupportLap u)
    (w : ∀ t, 0<p.slow.w t) {f : ℝ → ℝ} (c : Continuous f)
    (z : f 0=0)
    (h : ∀ t∈Icc (0:ℝ) 1,
      p.slow.e (u*t) ≠ -(spin (f t)*p.slow.e 0)) :
    p.totalTurn u-f 1∈Icc (-π) π := by
  let g (t : ℝ) := p.heading (u*t)-p.heading 0-f t
  have d : Continuous g :=
    (((p.heading_cont w).comp (continuous_const.mul continuous_id')).sub continuous_const).sub c
  have b (x : ℝ) : p.slow.e (u*x)=spin (g x)*(spin (f x)*p.slow.e 0) := by
    unfold g
    rw [←mul_assoc,spin_sub,←p.direction_sub (w 0) (w (u*x))]
  have j := confined_lift d (by simp [g,z]) (fun x i e => h x i
    (by rw [b x,e,neg_one_mul]))
  have t := p.heading_step l 0
  rw [zero_add] at t
  simpa only [g,mul_one,t,add_sub_cancel_left] using j

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem support_heading {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) (z : ∀ n x, 0<(p n).slow.w x) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 (σ*angleFrom W 0 L)) := by
  obtain ⟨σ,i,j⟩ := e.orientation
  let f (x : ℝ) := σ*angleFrom W 0 (L*x)
  have r := e.angular_c (Profile.trace a).wc
  have t : Continuous (angleFrom W 0) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_d r x).continuousAt
  have c : Continuous f := continuous_const.mul (t.comp (continuous_const.mul continuous_id'))
  have v : f 1=σ*angleFrom W 0 L := by unfold f;rw [mul_one]
  refine ⟨σ,i,lift_convergence ?_ ?_⟩
  · filter_upwards [a.avoid_antipode e l j] with n g
    rw [←v]
    exact (p n).compare_support (h n) (z n) c (by simp [f,angle_self]) g
  have b := a.scalar_period l (fun n => (p n).w_period (h n)) 0
  simp only [zero_add,(Profile.trace a).peak] at b
  rw [←e.return_spin i j (Profile.trace a).peak b (a.support_class e l h)]
  exact (a.multiplier_limit h l).congr fun n => ((p n).turn_factor (h n) (z n)).symm

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_heading
