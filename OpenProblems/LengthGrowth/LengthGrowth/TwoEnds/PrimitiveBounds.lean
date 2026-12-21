import LengthGrowth.TwoEnds.TwoValues

/-! # Reciprocals and indefinite integrals preserve pointwise difference bounds -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Gauge

variable {d₀ p q j z : ℝ}

namespace Pair

theorem reciprocal (h : Pair d₀ A p q) (a : 1/2 ≤ p) (b : 1/2 ≤ q)
    (r : 0 ≤ d₀) : Pair d₀ (2+4*A) p⁻¹ q⁻¹ := by
  have a' : 0 < p := by linarith
  have b' : 0 < q := by linarith
  have e : 2 ≤ 2+4*A := by linarith [h.nonneg]
  have k (s : ℝ) (w : 1/2 ≤ s) : |s⁻¹| ≤ 2 := by
    have j : 0 < s := by linarith
    rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ j]
    linarith
  refine ⟨(k _ a).trans e,(k _ b).trans e,?_⟩
  rw [inv_sub_inv' a'.ne' b'.ne',abs_mul,abs_mul,abs_sub_comm q p]
  have f := mul_le_mul (k _ a) h.diff (abs_nonneg _) (by norm_num)
  exact (mul_le_mul f (k _ b) (abs_nonneg _) ((by positivity : 0 ≤ |p⁻¹| * |p-q|).trans f)).trans
    (by linarith)

theorem integral (hu : Continuous u) (hv : Continuous v) (hs : 0 ≤ s)
    (h : ∀ y ∈ Icc 0 s, Pair d₀ A (u y) (v y)) :
    Pair d₀ (s*A) (∫ y in (0:ℝ)..s, u y) (∫ y in (0:ℝ)..s, v y) := by
  have r (f : ℝ → ℝ) (B : ℝ) (hf : ∀ y ∈ Icc 0 s, |f y| ≤ B) :
      |∫ y in (0:ℝ)..s, f y| ≤ s*B := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq ?_
    · rw [uIoc_of_le hs]
      intro y hy
      rw [Real.norm_eq_abs]
      exact hf y ⟨hy.1.le,hy.2⟩
    rw [sub_zero,abs_of_nonneg hs,mul_comm]
  refine ⟨r u A (fun y hy => (h y hy).left),r v A (fun y hy => (h y hy).right),?_⟩
  rw [← intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    mul_assoc]
  exact r _ _ fun y hy => (h y hy).diff

end Pair
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Pair.reciprocal
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Pair.integral
