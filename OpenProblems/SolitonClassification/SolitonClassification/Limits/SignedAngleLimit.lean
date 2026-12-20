import SolitonClassification.Limits.SignedWinding

/-! # The signed support angle converges with the orientation of the limiting ellipse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e
theorem signed_heading {u : ℕ → ℝ} {L : ℝ}
    {σ : ℝ} (k : Ellipse.Signed Y W σ) (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) (z : ∀ n x, 0<(p n).slow.w x) :
    Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 (σ*angleFrom W 0 L)) := by
  have i := k.1
  have j := e.signed_orientation k
  let f (x : ℝ) := σ*angleFrom W 0 (L*x)
  have r := e.angular_c (Profile.trace a).wc
  have t : Continuous (angleFrom W 0) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_d r x).continuousAt
  have c : Continuous f := continuous_const.mul (t.comp (continuous_const.mul continuous_id'))
  have v : f 1=σ*angleFrom W 0 L := by unfold f;rw [mul_one]
  refine lift_convergence ?_ ?_
  · filter_upwards [a.avoid_antipode e l j] with n g
    rw [←v]
    exact (p n).compare_support (h n) (z n) c (by simp [f,angle_self]) g
  have b := a.scalar_period l (fun n => (p n).w_period (h n)) 0
  simp only [zero_add,(Profile.trace a).peak] at b
  rw [←e.return_spin i j (Profile.trace a).peak b (a.support_class e l h)]
  exact (a.multiplier_limit h l).congr fun n => ((p n).turn_factor (h n) (z n)).symm


end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.signed_heading
