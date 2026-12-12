import LengthGrowth.ActualFlow.GapPoint
import LengthGrowth.ActualFlow.GapIntegral
import LengthGrowth.ActualFlow.GapContinuous

/-! Uniform spatial L² estimates on an affine slice. The mixed estimate
allows both the length discrepancy and the function to vary. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {a : Profile} {L C b c : ℝ} {u v : ℝ → ℝ}

private theorem split_square {f g : ℝ → ℝ} (hL : 0 ≤ L)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..L, (f x + g x)^2) ≤
      2 * ((∫ x in (0:ℝ)..L, (f x)^2) + ∫ x in (0:ℝ)..L, (g x)^2) := by
  have hi : IntervalIntegrable (fun x => (f x)^2) volume 0 L := (hf.pow 2).intervalIntegrable (μ := volume) 0 L
  have hj : IntervalIntegrable (fun x => (g x)^2) volume 0 L := (hg.pow 2).intervalIntegrable (μ := volume) 0 L
  rw [← intervalIntegral.integral_add hi hj, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hL (((hf.add hg).pow 2).intervalIntegrable 0 L)
    ((hi.add hj).const_mul 2)
  intro x _
  change (f x + g x)^2 ≤ 2*((f x)^2 + (g x)^2)
  linarith [sq_nonneg (f x - g x)]

theorem LocalControl.square (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hv : ContDiff ℝ 4 v) :
    (∫ x in (0:ℝ)..L, (scaleGap a L b v x)^2) ≤
      100 * (gapConstant a C)^2 * (nearScale L b)^2 * jetEnergy L v := by
  refine (gap_integral_100 (A := gapConstant a C * nearScale L b) (zero_le_one.trans hL)
    hv (scale_gap_cont h L b hv) (fun _ hx => H.gap h hL hb hv hx)).trans_eq ?_
  ring

theorem LocalControl.square_lip (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) (hv : ContDiff ℝ 4 v) :
    (∫ x in (0:ℝ)..L, (scaleGap a L b v x - scaleGap a L c v x)^2) ≤
      100 * (gapConstant a C)^2 * (b-c)^2 * jetEnergy L v := by
  refine (gap_integral_100 (A := gapConstant a C * |b-c|) (zero_le_one.trans hL)
    hv ((scale_gap_cont h L b hv).sub (scale_gap_cont h L c hv))
    (fun _ hx => H.gap_lip h hL hb hc hv hx)).trans_eq ?_
  rw [mul_pow,sq_abs]
  ring

theorem gap_estimate (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b c : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ {u v : ℝ → ℝ}, ContDiff ℝ 4 u → ContDiff ℝ 4 v →
        (∫ x in (0:ℝ)..L, (scaleGap a L b u x)^2) ≤
          D * (nearScale L b)^2 * jetEnergy L u ∧
        (∫ x in (0:ℝ)..L, (scaleGap a L b u x - scaleGap a L c v x)^2) ≤
          2*D * ((nearScale L b)^2 * jetEnergy L (u-v) + (b-c)^2 * jetEnergy L v) := by
  obtain ⟨C,H⟩ := local_control h
  have hp := H.pos
  refine ⟨100 * (gapConstant a C)^2,by unfold gapConstant; positivity,
    fun {L b c} hL hb hc {u v} hu hv => ⟨H.square h hL hb hu,?_⟩⟩
  have hd : ContDiff ℝ 4 (u-v) := hu.sub hv
  have ht := split_square (zero_le_one.trans hL) (scale_gap_cont h L b hd)
    ((scale_gap_cont h L b hv).sub (scale_gap_cont h L c hv))
  rw [scale_gap_sub a L b hu hv] at ht
  simp only [Pi.sub_apply, sub_add_sub_cancel] at ht
  have hi := H.square h hL hb hd
  rw [scale_gap_sub a L b hu hv] at hi
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add hi (H.square_lip h hL hb hc hv))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.gap_estimate
