import Migration.Carrier.MovingFrame.OrthogonalSystem
import Migration.Carrier.PhysicalLinearization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Extend a time coordinate smoothly past a lower boundary -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

def lower (a ε t : ℝ) := a + (t-a) * smoothTransition (1 + (t-a)/ε)

theorem lower_smooth (a ε : ℝ) : ContDiff ℝ ∞ (lower a ε) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_const.add
      ((contDiff_id.sub contDiff_const).div_const _))))

theorem lower_eq (s : 0 < ε) (h : a ≤ t) : lower a ε t = t := by
  rw [lower,smoothTransition.one_of_one_le (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr h) s.le)),mul_one,add_sub_cancel]

theorem lower_le (s : 0 < ε) (h : a ≤ b) (k : t ≤ b) : lower a ε t ≤ b := by
  rcases le_total a t with v|v
  · rwa [lower_eq s v]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v)
    (smoothTransition.nonneg _))).trans h

theorem lower_ge (s : 0 < ε) (a t : ℝ) : a-ε ≤ lower a ε t := by
  rcases le_total a t with v|v
  · rw [lower_eq s v]
    exact (sub_le_self a s.le).trans v
  rcases le_total (a-ε) t with r|r
  · have w := mul_le_mul_of_nonpos_left (smoothTransition.le_one (1+(t-a)/ε))
      (sub_nonpos.mpr v)
    unfold lower
    linarith
  have e : (t-a)/ε ≤ -1 := (div_le_iff₀ s).mpr (by linarith)
  rw [lower,smoothTransition.zero_of_nonpos (by linarith : 1+(t-a)/ε ≤ 0),mul_zero,add_zero]
  exact sub_le_self _ s.le

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.lower_smooth
#print axioms MigrationGeometry.Carrier.PhaseLinear.lower_eq
#print axioms MigrationGeometry.Carrier.PhaseLinear.lower_le
#print axioms MigrationGeometry.Carrier.PhaseLinear.lower_ge
