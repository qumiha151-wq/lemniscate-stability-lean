import LengthGrowth.ActualFlow.GapAction
import LengthGrowth.ActualFlow.GapRows

/-! Pointwise comparison for the lower-order part on the whole interval. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Real

variable {a : Profile} {L b c x C : ℝ} {v : ℝ → ℝ}

theorem LocalControl.lower (H : LocalControl a C)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hv : Continuous v) (hx : x ∈ Icc 0 L) :
    |scaledLower a L b v x - cutLower a L v x| ≤
      C * nearScale L b * exp (-(1/16)*x) * lowerSize v x := by
  exact lower_diff hx.1 (dilatedKernel_cont a L b x)
    (continuous_const.mul (smoothKernel_cont a x)) hv
    (H.cut hL hb hx) (fun _ hy => H.kernel hL hb hx hy)

theorem LocalControl.lower_lip (H : LocalControl a C)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hv : Continuous v) (hx : x ∈ Icc 0 L) :
    |scaledLower a L b v x - scaledLower a L c v x| ≤
      C * |b-c| * exp (-(1/16)*x) * lowerSize v x :=
  lower_diff hx.1 (dilatedKernel_cont a L b x)
    (dilatedKernel_cont a L c x) hv (H.lip hL hb hc hx) (fun _ hy => H.kernelLip hL hb hc hx hy)

def jetMajorant (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  |iteratedDeriv 4 v x| + |iteratedDeriv 2 v x| + |deriv v x| + |v x| +
    exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |v y|)

theorem lower_majorant (hx : 0 ≤ x) (v : ℝ → ℝ) :
    exp (-(1/16)*x) * lowerSize v x ≤ jetMajorant v x := by
  unfold lowerSize jetMajorant
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  apply le_trans (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith)))
  linarith only [abs_nonneg (iteratedDeriv 4 v x)]

theorem LocalControl.lower_bound (H : LocalControl a C)
    {δ y : ℝ} (hd : 0 ≤ δ) (hx : 0 ≤ x)
    (hy : |y| ≤ C * δ * exp (-(1/16)*x) * lowerSize v x) :
    |y| ≤ C * δ * jetMajorant v x := by
  refine hy.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (lower_majorant hx v) (mul_nonneg H.pos.le hd)


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.LocalControl.lower
#print axioms LengthGrowth.RotatingFront.Rows.Join.LocalControl.lower_lip
