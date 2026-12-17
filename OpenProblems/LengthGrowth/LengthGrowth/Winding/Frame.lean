import LengthGrowth.ActualFlow.ShortCurve
import LengthGrowth.ActualFlow.ShortDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex
open LengthGrowth.RotatingFront

/-- Coordinates of a reference arc in its own tangent frame. The second
equation expresses unit speed. All derivatives here use true arclength. -/
structure Body (K : ℝ → ℝ) (P : ℝ → ℂ) : Prop where
  start : P 0 = 0
  law : ∀ s, HasDerivAt P (1 - (K s : ℂ) * I * P s) s

/-- A curve in the fixed unit interval coordinate, with total length L. -/
structure Arc (L : ℝ) (k : ℝ → ℝ) (X T : ℝ → ℂ) : Prop where
  pos : 0 < L
  start : X 0 = 0
  unit : ∀ z, ‖T z‖ = 1
  dx : ∀ z, HasDerivAt X ((L:ℂ)*T z) z
  dt : ∀ z, HasDerivAt T ((L:ℂ)*(k z:ℂ)*I*T z) z

variable {L A ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

theorem frame_deriv (a : Arc L k X T) (b : Body K P) (z : ℝ) :
    HasDerivAt (fun y => X y - T y * P (L*y))
      ((L:ℂ)*((K (L*z) - k z:ℝ):ℂ)*I*T z*P (L*z)) z := by
  have h := (b.law (L*z)).scomp z ((hasDerivAt_id' z).const_mul L)
  rw [mul_one, Complex.real_smul] at h
  apply ((a.dx z).sub ((a.dt z).mul h)).congr_deriv
  simp only [Function.comp_apply, Complex.ofReal_sub]
  ring

/-- The position error costs only one integral of the curvature error.
There is no factor involving a bound for either curvature. -/
theorem frame_bound (a : Arc L k X T) (b : Body K P) (hA : ∀ s, 0 ≤ s → ‖P s‖ ≤ A)
    (h : ∀ u ∈ Icc (0:ℝ) 1, |k u - K (L*u)| ≤ ε)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ‖X z - T z * P (L*z)‖ ≤ L*ε*A*z := by
  have hi : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have j := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (frame_deriv a b x).hasDerivWithinAt)
    (C := L*ε*A) (fun x hx => by
      simp only [norm_mul, Complex.norm_I, a.unit, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos a.pos, abs_sub_comm (K (L*x))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h x hx) a.pos.le)
        (hA _ (mul_nonneg a.pos.le hx.1)) (norm_nonneg _) (mul_nonneg a.pos.le
          ((abs_nonneg _).trans (h x hx)))) hi hz
  simpa only [a.start, mul_zero, b.start, sub_zero, Real.norm_eq_abs, abs_of_nonneg hz.1]
    using j

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.frame_deriv
#print axioms LengthGrowth.Winding.frame_bound
