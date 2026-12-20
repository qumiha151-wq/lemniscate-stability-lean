import SolitonClassification.Gap.StationaryLoad

/-! # The impulse vanishes without rescaling and longitudinal kinetic terms vanish at extrema -/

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

namespace Calm
variable {s : Support} (c : Calm s)
include c


theorem bottom_impulse : |s.impulse s.bottom|≤4*ceiling*s.ν := by
  have h := (abs_le.mp c.bottom_control).2
  have k : s.W s.bottom ≤ 2*s.ν^2 :=
    (div_le_iff₀ (sq_pos_of_pos s.νp)).mp (by linarith only [h,c.tiny])
  rw [Support.impulse,abs_mul,abs_of_pos (c.wp _)]
  calc
    _ ≤ 2*s.ν^2*(2*s.height s.bottom) :=
      mul_le_mul k (c.y _) (abs_nonneg _) (by positivity)
    _ = 4*(s.ν*s.height s.bottom)*s.ν := by ring
    _ ≤ _ := by have := s.νp;gcongr;exact s.vh _

end Calm

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem impulse (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).impulse (t n)) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n => (s n).bottom
  have l := a.thin.const_mul (4*ceiling)
  rw [mul_zero] at l
  have e : Tendsto (fun n => (s n).impulse (b n)) atTop (𝓝 0) :=
    tends_zero l fun n => (a.directed n).bottom_impulse
  have f := (a.impulse_diff t b).mul a.thin
  rw [mul_zero] at f
  refine tends_by_sub (f.congr ?_) e
  intro n
  rw [←sub_div,div_mul_cancel₀ _ (s n).νp.ne']

theorem stationary_sq (t : ℕ → ℝ) (h : ∀ n, (s n).vw (t n)=0) :
    Tendsto (fun n => (s n).W (t n)*(s n).X (t n)^2) atTop (𝓝 0) := by
  have l := ((a.stationary_load t h).pow 2).const_mul 2
  norm_num at l
  apply tends_zero l
  intro n
  rw [abs_of_nonneg (mul_nonneg ((a.directed n).wp _).le (sq_nonneg _)),
    mul_pow,(s n).eq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((a.directed n).w _).2 (sq_nonneg _)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.stationary_sq
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.impulse
