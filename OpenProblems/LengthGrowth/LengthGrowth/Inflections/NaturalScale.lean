import LengthGrowth.Inflections.PositiveAverage

/-! # Passing between the exact clock and the natural physical dilation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


variable {r L : ℝ → ℝ} {Z : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}

theorem dilation_pos {t : ℝ} (h : 0 ≤ t) : 0 < dilation t := by
  unfold dilation
  positivity

theorem dilation_gap {x : ℂ} {r t A : ℝ} (h : 0 ≤ t) (p : 0 < r)
    (i : ‖x/(dilation t:ℂ)‖ ≤ A) :
    ‖x/(dilation t:ℂ) - x/(r:ℂ)‖ ≤ A * |dilation t / r - 1| := by
  have j : x/(dilation t:ℂ) - x/(r:ℂ) =
      x/(dilation t:ℂ) * ((1:ℝ)-dilation t/r : ℝ) := by
    push_cast
    have a : (dilation t : ℂ) ≠ 0 := by exact_mod_cast (dilation_pos h).ne'
    have b : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp
  rw [j,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right i (abs_nonneg _)

theorem mean_comparison {t r A ε D : ℝ} {z : ℝ → ℂ} {v : ℝ → ℝ} {f g : ℂ → ℝ}
    (h : 0 ≤ t) (p : 0 < r) (v₀ : Continuous v) (v₁ : ∀ u, 0 < v u)
    (c : Continuous z) (a : Continuous f) (b : Winding.Test g) (d : 0 < D)
    (i : ∀ u, ‖z u / (dilation t:ℂ)‖ ≤ A)
    (e : ∀ x ∈ Metric.closedBall (0:ℂ) A, ∀ y, |f x - D*g y| ≤ ε + D*‖x-y‖) :
    |mean (dilation t) z v f - D*mean r z v g| ≤ ε + D*(A*|dilation t/r-1|) := by
  apply average_comparison (f:=fun u => f (z u/(dilation t:ℂ))) (g:=fun u => g (z u/(r:ℂ)))
    (by norm_num) v₀ v₁ (a.comp (c.div_const _)) (b.cont.comp (c.div_const _))
  intro u
  have m : z u/(dilation t:ℂ) ∈ Metric.closedBall (0:ℂ) A := by
    simpa using i u
  exact (e _ m _).trans (by gcongr; exact dilation_gap h p (i u))

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.dilation_gap
#print axioms LengthGrowth.Inflections.mean_comparison
