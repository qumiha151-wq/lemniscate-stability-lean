import SolitonClassification.Gap.RawImpulse

/-! # Return both normalized first integrals to the physical variables -/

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


theorem energy_error (t : ℝ) :
    |s.energy t-s.A.w t*s.sumSq t|≤6*s.cap*ceiling^2 := by
  have h := square_error (s.x_error t) (c.x t) (s.x_le t)
  have k := square_error (s.y_error t) (c.y t) (s.y_le t)
  rw [Support.energy,Support.sumSq,←mul_sub,abs_mul,abs_of_pos (s.wp _)]
  calc
    _ ≤ s.A.w t*(6*s.err t*s.height t^2) := by
      apply mul_le_mul_of_nonneg_left _ (s.wp _).le
      rw [abs_le] at h k ⊢
      constructor <;> linarith only [h.1,h.2,k.1,k.2]
    _ = 6*s.err t*(s.A.w t*s.height t^2) := by ring
    _ ≤ _ := mul_le_mul (by gcongr;exact s.err_le _) (s.wh _)
      (mul_nonneg (s.wp _).le (sq_nonneg _)) (mul_pos (by norm_num) s.cap_pos).le

end Calm

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem relative_W (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).W (t n)/(s n).A.w (t n)) atTop (𝓝 1) := by
  apply tends_by_sub _ (tendsto_const_nhds (x := (1:ℝ)))
  apply tends_zero a.cap
  intro n
  have h := (s n).wp (t n)
  rw [div_sub_one h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm]
  exact ((s n).w_error _).trans (mul_le_mul_of_nonneg_left ((s n).err_le _) h.le)

theorem energy (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).energy (t n)) atTop (𝓝 (3*γ)) := by
  have l := (a.mass t).div (a.relative_W t) one_ne_zero
  rw [div_one] at l
  have e := (a.cap.const_mul 6).mul_const (ceiling^2)
  rw [mul_zero,zero_mul] at e
  refine tends_by_sub (tends_zero e fun n => (a.directed n).energy_error (t n)) (l.congr fun n => ?_)
  simp only [Pi.div_apply,Support.mass,div_div_eq_mul_div]
  have h := (a.directed n).wp (t n)
  field_simp

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.relative_W
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.energy
