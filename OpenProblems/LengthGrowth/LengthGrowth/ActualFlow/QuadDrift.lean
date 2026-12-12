import LengthGrowth.ActualFlow.ScaleAlgebra
import LengthGrowth.ActualFlow.ScaleEndBound

/-! A Lipschitz estimate for the nonlinear part of the tangential velocity.
The coefficient gains the amplitude of the two perturbation jets. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private def rest (K u : ℝ → ℝ) (x : ℝ) := endpointRest 1 (K x) (u x) (deriv u x)

private theorem rest_eq (K u : ℝ → ℝ) (s : ℝ) :
    gNonlin K u s = -u s * deriv u s + ∫ x in (0:ℝ)..s, rest K u x := by
  unfold gNonlin
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold rest endpointRest
  ring

private theorem rest_cont {K u : ℝ → ℝ} (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 1 u) :
    Continuous (rest K u) := by
  have k := hK.continuous
  have c := hu.continuous
  have p := hu.continuous_deriv le_rfl
  unfold rest endpointRest
  fun_prop

theorem quad_drift_lip {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s δ : ℝ} {K u w : ℝ → ℝ},
      0 ≤ s → δ ≤ 1 → ContDiff ℝ 1 K → ContDiff ℝ 1 u → ContDiff ℝ 1 w →
      (∀ x ∈ Icc (0:ℝ) s, |K x| ≤ D ∧ |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧
        |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      |gNonlin K u s - gNonlin K w s| ≤ C * δ *
        (|u s - w s| + |deriv u s - deriv w s| +
          ∫ x in (0:ℝ)..s, |u x - w x| + |deriv u x - deriv w x|) := by
  let C := 1 + 4*endCoeff D
  have he := endCoeff_nonneg hD.le
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro s δ K u w hs hδ hK hu hw h
  let d (x : ℝ) := |u x - w x| + |deriv u x - deriv w x|
  have cd : Continuous d := (hu.continuous.sub hw.continuous).abs.add
    ((hu.continuous_deriv le_rfl).sub (hw.continuous_deriv le_rfl)).abs
  have dn (x : ℝ) : 0 ≤ d x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨_,us,_,_,ws⟩ := h s ⟨hs,le_rfl⟩
  have hn := (abs_nonneg _).trans us
  rw [rest_eq,rest_eq,add_sub_add_comm,mul_add (C*δ)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [show -u s * deriv u s - -w s * deriv w s =
      -(u s - w s)*deriv w s - u s*(deriv u s - deriv w s) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_neg,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ws (abs_nonneg _))
      (mul_le_mul_of_nonneg_right us (abs_nonneg _))).trans ?_
    rw [mul_comm _ δ,← mul_add]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn hC) (dn s)
  · have iu := (rest_cont hK hu).intervalIntegrable 0 s (μ := volume)
    have iw := (rest_cont hK hw).intervalIntegrable 0 s (μ := volume)
    rw [← intervalIntegral.integral_sub iu iw,← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hs).trans
      (intervalIntegral.integral_mono_on hs (iu.sub iw).abs
        ((cd.intervalIntegrable 0 s).const_mul (C*δ)) ?_)
    intro x hx
    obtain ⟨k,p,q,r,t⟩ := h x hx
    refine (endpointRest_point (m := 1) (by norm_num) (by norm_num) k
      (p.trans hδ) (r.trans hδ) (deriv u x) (deriv w x)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (dn x)
    have e := mul_le_mul_of_nonneg_left
      (show |u x|+|w x|+|deriv u x|+|deriv w x| ≤ 4*δ by linarith) he
    unfold C
    linarith

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.quad_drift_lip
