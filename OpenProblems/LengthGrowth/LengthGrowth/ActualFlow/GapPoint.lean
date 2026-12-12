import LengthGrowth.ActualFlow.GapHigh
import LengthGrowth.ActualFlow.GapLower

/-! The affine linearization error is uniformly small when the length
error is small and the initial interval is long. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Real

variable {a : Profile} {L b c x C : ℝ} {v : ℝ → ℝ}

def gapConstant (a : Profile) (C : ℝ) := 512*(1+|a.w|)+C

theorem high_majorant (hx : 0 ≤ x) (v : ℝ → ℝ) : highSize v x ≤ jetMajorant v x := by
  have h : 0 ≤ ∫ y in (0:ℝ)..x, |v y| := intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right
    (mul_nonneg (exp_pos _).le h))

private theorem combine (hL : 1 ≤ L) (hx : 0 ≤ x)
    {q r δ z : ℝ} (hz : 0 ≤ z) (hδ : z ≤ δ)
    (h₁ : |q| ≤ 512*(1+|a.w|)*(z/L)*highSize v x)
    (h₂ : |r| ≤ C * δ * jetMajorant v x) :
    |q + r| ≤ gapConstant a C * δ * jetMajorant v x := by
  have hi : 0 ≤ highSize v x := by unfold highSize; positivity
  have hd := (div_le_self hz hL).trans hδ
  rw [gapConstant,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
      (high_majorant hx v) hi (mul_nonneg (by positivity) (hz.trans hδ)))) h₂)

theorem LocalControl.gap (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hv : ContDiff ℝ 4 v) (hx : x ∈ Icc 0 L) :
    |scaleGap a L b v x| ≤ gapConstant a C * nearScale L b * jetMajorant v x := by
  rw [gap_formula h hL hb hv hx.1]
  exact combine hL hx.1 (abs_nonneg b) (le_add_of_nonneg_right (exp_pos _).le)
    (high_change a hL hb v x)
    (H.lower_bound (nearScale_pos L b).le hx.1 (H.lower hL hb hv.continuous hx))

theorem LocalControl.gap_lip (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hv : ContDiff ℝ 4 v) (hx : x ∈ Icc 0 L) :
    |scaleGap a L b v x - scaleGap a L c v x| ≤
      gapConstant a C * |b-c| * jetMajorant v x := by
  rw [gap_formula h hL hb hv hx.1,gap_formula h hL hc hv hx.1,add_sub_add_comm,
    sub_sub_sub_cancel_right]
  exact combine hL hx.1 (abs_nonneg _) le_rfl (high_lip a hL hb hc v x)
    (H.lower_bound (abs_nonneg _) hx.1 (H.lower_lip hL hb hc hv.continuous hx))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.LocalControl.gap
#print axioms LengthGrowth.RotatingFront.Rows.Join.LocalControl.gap_lip
