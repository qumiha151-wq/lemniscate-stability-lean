import SolitonClassification.Gap.AngularTime

/-! # Relative limits of the angular speed and the transverse component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem quotient {u : ℕ → ℝ} {B : ℝ} {t : ℕ → ℝ}
    (h : ∀ n, |u n|≤B*(s n).cap* |(s n).Y (t n)|) :
    Tendsto (fun n => u n/(s n).Y (t n)) atTop (𝓝 0) := by
  have k := a.cap.const_mul B
  rw [mul_zero] at k
  refine tends_zero k fun n => ?_
  rw [abs_div,div_le_iff₀ (abs_pos.mpr ((a.directed n).y_ne _))]
  exact h n

theorem angular (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).vU (t n)/(s n).Y (t n)) atTop (𝓝 1) := by
  have f : Tendsto (fun n => ((s n).vU (t n)-(s n).Y (t n))/(s n).Y (t n)) atTop (𝓝 0) := by
    apply a.quotient (B := 960)
    intro n
    have h := abs_le.mp ((a.directed n).rate (t n))
    rw [Support.vU,abs_le]
    constructor <;> linarith only [h.1,h.2]
  apply tends_by_sub _ (tendsto_const_nhds (x := (1:ℝ)))
  exact f.congr fun n => (div_sub_one ((a.directed n).y_ne (t n))).symm

theorem transverse (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).A.y (t n)/(s n).Y (t n)) atTop (𝓝 1) := by
  have f : Tendsto (fun n => ((s n).A.y (t n)-(s n).Y (t n))/(s n).Y (t n)) atTop (𝓝 0) := by
    apply a.quotient (B := 160)
    intro n
    rw [abs_sub_comm]
    exact ((s n).y_error _).trans ((a.directed n).relative _)
  apply tends_by_sub _ (tendsto_const_nhds (x := (1:ℝ)))
  exact f.congr fun n => (div_sub_one ((a.directed n).y_ne (t n))).symm

theorem y_time (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).A.y (t n)/(s n).vU (t n)) atTop (𝓝 1) := by
  have h := (a.transverse t).div (a.angular t) one_ne_zero
  rw [div_one] at h
  exact h.congr fun n => div_div_div_cancel_right₀ ((a.directed n).y_ne _) _ _

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.angular
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.y_time
