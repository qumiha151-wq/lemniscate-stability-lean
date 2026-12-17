import LengthGrowth.Winding.Tracking
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
open Real (pi_pos)
def Test (f : ℂ → ℝ) := ∀ u v : ℂ, |f u - f v| ≤ ‖u-v‖

theorem Test.cont {f : ℂ → ℝ} (h : Test f) : Continuous f := by
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm,Real.norm_eq_abs] using h x y
  exact hl.continuous

theorem uniform_integral {a b C : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, |g x| ≤ C) :
    |∫ x in a..b, g x| ≤ (b-a)*C := by
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  have k := intervalIntegral.integral_mono_on (μ := volume) hab (hg.norm.intervalIntegrable a b)
    (g := fun _ => C) intervalIntegrable_const (fun x hx => by
      rw [Real.norm_eq_abs]
      exact h x hx)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using k

theorem spin_cont : Continuous spin :=
  continuous_iff_continuousAt.mpr fun s => (spin_d s).continuousAt

theorem circle_cont : Continuous circle := spin_cont.mul continuous_const

theorem circle_norm (x : ℝ) : ‖circle x‖ = 1 := by
  simp [circle,spin_norm]

theorem circle_period : Function.Periodic circle (2*Real.pi) := by
  intro s
  unfold circle spin
  push_cast
  rw [add_mul,Complex.exp_periodic _]

def uniform (f : ℂ → ℝ) : ℝ := (∫ s in (0:ℝ)..2*Real.pi, f (circle s)) / (2*Real.pi)

theorem integral_centered (f : ℂ → ℝ) (hf : Continuous f) (x : ℝ) :
    ∫ s in x..x+2*Real.pi, f (circle s) - uniform f = 0 := by
  have hc : Continuous (fun s => f (circle s)) := hf.comp circle_cont
  have hp : Function.Periodic (fun s => f (circle s)) (2*Real.pi) := circle_period.comp f
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    hp.intervalIntegral_add_eq x 0,zero_add,intervalIntegral.integral_const,smul_eq_mul,
    add_sub_cancel_left,uniform,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),sub_self]

theorem Test.osc {f : ℂ → ℝ} (h : Test f) (x : ℝ) :
    |f (circle x) - uniform f| ≤ 2 := by
  have hc : Continuous (fun s => f (circle s)) := h.cont.comp circle_cont
  have d : Continuous (fun s => f (circle x) - f (circle s)) := continuous_const.sub hc
  have hp : 0 < 2*Real.pi := by positivity
  have hi := uniform_integral d hp.le (C := 2) (fun s _ =>
    (h _ _).trans ((norm_sub_le _ _).trans (by rw [circle_norm,circle_norm]; norm_num)))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,uniform,mul_sub,mul_div_cancel₀ _ hp.ne']
  simpa [abs_of_pos hp] using hi

theorem Test.arc {f : ℂ → ℝ} (h : Test f) (x : ℝ) :
    |∫ s in x..0, f (circle s) - uniform f| ≤ 4*Real.pi := by
  let g (s : ℝ) := f (circle s) - uniform f
  have hc : Continuous g := (h.cont.comp circle_cont).sub continuous_const
  have hp : Function.Periodic (fun y => ∫ s in y..0, g s) (2*Real.pi) := by
    intro y
    have h0 : (∫ s in y..y+2*Real.pi, g s) = 0 := integral_centered f h.cont y
    have eq := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable y (y+2*Real.pi)) (hc.intervalIntegrable (y+2*Real.pi) 0)
    rw [h0,zero_add] at eq
    exact eq
  obtain ⟨y,hy,eq⟩ := hp.exists_mem_Ico (by positivity) x (-(2*Real.pi))
  have l : y ≤ 0 := by linarith only [hy.2]
  change |∫ s in x..0, g s| ≤ _
  rw [eq]
  exact (uniform_integral hc l (C := 2) (fun s _ => h.osc s)).trans
    (by linarith only [hy.1])

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Test.cont
#print axioms LengthGrowth.Winding.integral_centered
#print axioms LengthGrowth.Winding.Test.osc
#print axioms LengthGrowth.Winding.Test.arc
