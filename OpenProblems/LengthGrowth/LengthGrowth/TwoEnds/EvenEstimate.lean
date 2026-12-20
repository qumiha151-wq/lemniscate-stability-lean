import LengthGrowth.ActualFlow.EdgePair
import LengthGrowth.ActualFlow.RowsLine
import LengthGrowth.ActualFlow.ShortDrift

/-! # Uniform even-sector derivative and lower-order estimates on a complex half-plane -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}

def low (d : E) := ‖d.val 0‖ + ‖d.val 1‖ + ‖d.val 2‖

def LowerOrder (K : E →L[ℂ] H) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ d, ‖K d‖ ≤ B*low d

theorem even_interpolation (d : E) :
    ‖d.val 1‖^2 ≤ ‖d.val 0‖ * ‖d.val 2‖ := by
  have v : inner ℂ (d.val 1) (d.val 1) = -inner ℂ (d.val 0) (d.val 2) :=
    jet_parts d.property.1 d.property.1 0 1 (Or.inr d.property.2.1)
  have h := norm_inner_le_norm (𝕜:=ℂ) (d.val 0) (d.val 2)
  have i (x : H) : inner ℂ x x = (‖x‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
  rwa [← norm_neg,← v,i,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_norm] at h

theorem even_estimates (hz : -(1/4) ≤ z.re) (d : E) :
    ‖d.val 1‖ ≤ 61/10*‖op z d‖ ∧ (1+‖z‖)*‖d.val 0‖ ≤ 10*‖op z d‖ ∧
      scale z * low d ≤ 40*‖op z d‖ ∧ ‖d.val 2‖ ≤ 17*‖op z d‖ := by
  have a : inner ℂ (d.val 0) (op z d) =
      (z+7/16) * (‖d.val 0‖ : ℂ)^2 + (‖d.val 2 + (5/4:ℂ) • d.val 0‖ : ℂ)^2 :=
    jet_energy z d.val d.property.1 (Or.inr d.property.2)
  have k := norm_inner_le_norm (𝕜:=ℂ) (d.val 0) (op z d)
  rw [a] at k
  have h := norm_sub_le (d.val 2+(5/4:ℂ) • d.val 0) ((5/4:ℂ) • d.val 0)
  rw [add_sub_cancel_right,norm_smul,show ‖(5/4:ℂ)‖ = 5/4 by simp] at h
  apply derivative_scalar hz (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) k _ h
  exact (even_interpolation d).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_interpolation
#print axioms LengthGrowth.TwoEnds.even_estimates
