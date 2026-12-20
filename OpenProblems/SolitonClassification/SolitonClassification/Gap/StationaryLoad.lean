import SolitonClassification.Gap.StressBracket

/-! # Small longitudinal load at a stationary corrected stress -/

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

open Exponential
namespace Support
variable (s : Support)


theorem stationary_x {t : ℝ} (h : s.vw t=0) :
    |s.X t| ≤ 3*(s.err t*s.height t) := by
  have v := s.vw_error t
  rw [h,zero_add,abs_mul,abs_of_pos (s.wp t),mul_assoc] at v
  have i := (le_of_mul_le_mul_left v (s.wp t))
  rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (show (0:ℝ)<3 by norm_num)] at i
  linarith only [i,abs_sub_abs_le_abs_sub (s.X t) (s.A.x t),s.x_error t,abs_nonneg (s.A.x t)]

theorem stationary_load {t : ℝ} (h : s.vw t=0) :
    |s.rad t*s.X t|≤3*s.cap*ceiling := by
  rw [abs_mul,abs_of_pos (s.rp t)]
  calc
    _ ≤ s.rad t*(3*(s.err t*s.height t)) := mul_le_mul_of_nonneg_left (s.stationary_x h) (s.rp _).le
    _ = 3*s.err t*(s.rad t*s.height t) := by ring
    _ ≤ _ := mul_le_mul (by gcongr; exact s.err_le _) (s.rh _) (mul_pos (s.rp _) (s.hp _)).le
      (mul_pos (by norm_num) s.cap_pos).le

end Support

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem top : Tendsto (fun n => (s n).W (s n).top) atTop (𝓝 1) :=
  tends_by_sub (tends_zero a.cap fun n => (s n).top_control) tendsto_const_nhds

theorem bottom : Tendsto (fun n => (s n).W (s n).bottom/(s n).ν^2) atTop (𝓝 1) :=
  tends_by_sub (tends_zero a.cap fun n => (a.directed n).bottom_control) tendsto_const_nhds

theorem stationary_load (t : ℕ → ℝ) (h : ∀ n, (s n).vw (t n)=0) :
    Tendsto (fun n => (s n).rad (t n)*(s n).X (t n)) atTop (𝓝 0) := by
  have w := (a.cap.const_mul 3).mul_const ceiling
  rw [mul_zero,zero_mul] at w
  exact tends_zero w fun n => (s n).stationary_load (h n)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.top
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.bottom
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.stationary_load
