import SolitonClassification.Limits.CompareTurn
import SolitonClassification.Limits.AvoidAntipode
import SolitonClassification.Limits.EllipseMoments

/-! # Exact eventual turning of the physical curve, including multiple elliptic circuits -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem winding {L : ℝ} {q : ℕ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (e : Ellipse Y W) (m : EllipseMoments Y W L q) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ᶠ n in atTop, (p n).rotation=σ*(q*(2*π)) := by
  obtain ⟨σ,i,j⟩ := e.orientation
  obtain ⟨δ,d,u⟩ := a.elliptic_floor l e
  let f (x : ℝ) := σ*angleFrom W 0 (L*x)
  have r := e.angular_c (Profile.trace a).wc
  have t : Continuous (angleFrom W 0) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_d r x).continuousAt
  have c : Continuous f := continuous_const.mul (t.comp (continuous_const.mul continuous_id'))
  have v : f 1=σ*(q*(2*π)) := by unfold f;rw [mul_one,m.turns]
  have k : spin (f 1)=1 := by
    rw [v]
    rcases i with h|h
    · rw [h,one_mul,spin_full]
    have b := spin_sub 0 (q*(2*π))
    rw [h,neg_one_mul]
    simpa only [spin_full,mul_one,spin_zero,zero_sub] using b
  refine ⟨σ,i,?_⟩
  filter_upwards [a.avoid_antipode e l j,u] with n g w
  exact ((p n).compare_turn (fun x => d.trans_le (w x)) c
    (by simp [f,angle_self]) k g).trans v

theorem circuits {L : ℝ} {q : ℕ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (e : Ellipse Y W) (m : EllipseMoments Y W L q) :
    ∀ᶠ n in atTop, |(p n).rotation|=q*(2*π) := by
  obtain ⟨σ,i,v⟩ := a.winding l e m
  filter_upwards [v] with n k
  rw [k,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤q*(2*π))]
  rcases i with rfl|rfl <;> simp

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.winding
#print axioms ClosedSimilarity.Limits.Convergence.circuits
