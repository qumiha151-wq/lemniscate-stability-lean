import SolitonClassification.Counting.CubicLimit

/-! # From a signed cubic displacement to a positive two-thirds power. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

open LocalArc

variable {f g : ℕ → Track} {x y H : ℕ → ℝ} {B C : ℝ}

def twoThirds (t : ℝ) := t^(2/3:ℝ)

theorem pow_scale {a : ℝ} (w : 0<a) (t : ℝ) :
    twoThirds |a*t^3|=twoThirds a*t^2 := by
  unfold twoThirds
  rw [abs_mul,abs_of_pos w,abs_pow,mul_rpow w.le (by positivity),
    ←Real.rpow_natCast_mul (abs_nonneg t) 3,
    show (↑(3:ℕ):ℝ)*(2/3:ℝ)=2 by norm_num,Real.rpow_two,sq_abs]

theorem square_limit (a : Tendsto (fun n => H n*x n^3) atTop (𝓝 C))
    (k : ∀ n, 0<H n) :
    Tendsto (fun n => twoThirds (H n)*x n^2) atTop (𝓝 (twoThirds |C|)) := by
  apply (((continuousAt_rpow_const |C| (2/3) (Or.inr (by norm_num))).tendsto).comp a.abs).congr
  exact fun n => pow_scale (k n) _

theorem small_power (a : Tendsto H atTop atTop) (k : ∀ n, 0<H n) :
    Tendsto (fun n => twoThirds (H n)*(H n)⁻¹) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/3:ℝ))).comp a).congr
  intro n
  rw [Function.comp_apply,show -(1/3:ℝ)=2/3-1 by norm_num,rpow_sub (k n),rpow_one,
    div_eq_mul_inv,twoThirds]

theorem FlatSpeed.drift (h : FlatSpeed f H B) (k : ∀ n, 0<H n)
    (t : Tendsto H atTop atTop) (v : Tendsto x atTop (𝓝 0))
    (a : Tendsto (fun n => H n*x n^3) atTop (𝓝 C)) :
    Tendsto (fun n => twoThirds (H n)*deriv (f n).X (x n)) atTop
      (𝓝 (B*twoThirds |C|)) := by
  obtain ⟨P,Q,p,q,e⟩ := h.horizontal x v
  have y := (p.mul (square_limit a k)).add ((small_power t k).mul q)
  rw [mul_zero,add_zero] at y
  apply y.congr'
  filter_upwards [e] with n u
  rw [u]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.FlatSpeed.drift
