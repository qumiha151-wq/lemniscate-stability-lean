import Migration.Carrier.Evolution.TimeInterchange

/-! # One input frequency yields a solution of the full slow Fourier system -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}
variable {a b : ℝ} {n : ℤ} {f : ℝ → ℂ}

namespace Rate
variable (h : Rate c A B d)
include h

theorem response_product (σ ν a t : ℝ) (n : ℤ) (j : Continuous f) :
    HasSum (fun m => coef c (σ*t) m * response (K c σ ν (n-m)) a f t)
      (response (W c σ ν n) a f t) := by
  obtain ⟨C,v⟩ := h.uniform_row σ ν t a j
  have s : Summable (fun m => ‖coef c (σ*t) m‖) := (h.rate_cell (σ*t)).fast.summable_norm
  let G := fun m r => coef c (σ*t) m * (K c σ ν (n-m) t r*f r)
  have p (m) : Continuous (G m) :=
    continuous_const.mul (((h.K_cont σ ν (n-m)).comp
      ((continuous_const (y := t)).prodMk continuous_id)).mul j)
  have w (m) (r) (hr : r ∈ uIcc a t) : ‖G m r‖ ≤ ‖coef c (σ*t) m‖ * C := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (v r hr _) (norm_nonneg _)
  have b (r : ℝ) (_ : r ∈ uIcc a t) : HasSum (fun m => G m r) (W c σ ν n t r*f r) := by
    simpa only [G,mul_assoc] using (h.kernel_product σ ν t r n).mul_right (f r)
  simpa only [G,intervalIntegral.integral_const_mul,response] using
    integrate_series p (s.mul_right C) w b

theorem impulse (σ ν a : ℝ) (l m : ℤ) (j : Continuous f) (t : ℝ) :
    let z := fun n => response (K c σ ν (n-l)) a f
    HasDerivAt (z m)
      ((if m = l then f t else 0) - (ν:ℂ)*∑' k, coef c (σ*t) k * z (m-k) t) t := by
  apply (h.response_deriv σ ν (m-l) a j t).congr_deriv
  have v := (h.response_product σ ν a t (m-l) j).tsum_eq
  rw [← v]
  simp only [sub_right_comm m l]
  by_cases e : m = l
  · simp [e]
  simp [e,Pi.single_eq_of_ne (sub_ne_zero.mpr e)]

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.response_product
#print axioms MigrationGeometry.Carrier.Evolution.Rate.impulse
