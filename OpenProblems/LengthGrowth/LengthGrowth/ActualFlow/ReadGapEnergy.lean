import LengthGrowth.ActualFlow.ReadGapMem
import LengthGrowth.ActualFlow.GapIntegral

/-! Square-integral estimates for a continuous slice. The derivatives of
orders one, two and four need only belong to L². The same constant as for
classical slices works with these weaker assumptions. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 800000

private theorem read_five_terms (a b c d e : ℝ) :
    (|a| + |b| + |c| + |d| + e)^2 ≤
      20 * (d^2 + c^2 + b^2 + a^2) + 5/4 * e^2 := by
  have hs : (|a| + |b| + |c| + |d|)^2 ≤ 4 * (d^2 + c^2 + b^2 + a^2) := by
    linarith [sq_nonneg (|a|-|b|), sq_nonneg (|c|-|d|), sq_nonneg (|a|+|b|-|c|-|d|),
      sq_abs a, sq_abs b, sq_abs c, sq_abs d]
  linarith [sq_nonneg (4*(|a|+|b|+|c|+|d|) - e)]

variable {L A b c C : ℝ} {f v : ℝ → ℝ} {a : Profile}

theorem gap_square_mem (hL : 0 ≤ L)
    (hv : Continuous v) (h₁ : MemLp (deriv v) 2 (endMeasure L))
    (h₂ : MemLp (iteratedDeriv 2 v) 2 (endMeasure L))
    (h₄ : MemLp (iteratedDeriv 4 v) 2 (endMeasure L))
    (hf : AEStronglyMeasurable f (endMeasure L))
    (hb : ∀ᵐ x ∂endMeasure L, |f x| ≤ A * jetMajorant v x) :
    MemLp f 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (f x)^2) ≤ 100 * A^2 * jetEnergy L v := by
  let J (x : ℝ) := (v x)^2 + (deriv v x)^2 + (iteratedDeriv 2 v x)^2 + (iteratedDeriv 4 v x)^2
  let V (x : ℝ) := Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |v y|)
  have hv₂ : Integrable (fun x => (v x)^2) (endMeasure L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp ((hv.pow 2).intervalIntegrable 0 L)
  have hJ : Integrable J (endMeasure L) :=
    ((hv₂.add h₁.integrable_sq).add h₂.integrable_sq).add h₄.integrable_sq
  have hV : Continuous V := by
    have he : Continuous (fun x : ℝ => Real.exp (-(1/16)*x)) := by fun_prop
    exact he.mul (scale_cont v hv)
  have hV₂ : Integrable (fun x => (V x)^2) (endMeasure L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp ((hV.pow 2).intervalIntegrable 0 L)
  have heq : (∫ x, J x ∂endMeasure L) = jetEnergy L v := by
    rw [jetEnergy, intervalIntegral.integral_of_le hL]
  have h₀ : (∫ x in (0:ℝ)..L, (v x)^2) ≤ jetEnergy L v := by
    rw [intervalIntegral.integral_of_le hL, ← heq]
    apply integral_mono hv₂ hJ
    intro x
    change (v x)^2 ≤ J x
    unfold J
    linarith [sq_nonneg (deriv v x), sq_nonneg (iteratedDeriv 2 v x),
      sq_nonneg (iteratedDeriv 4 v x)]
  have hVb : (∫ x, (V x)^2 ∂endMeasure L) ≤ 64 * jetEnergy L v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 64))
    rw [endMeasure, ← intervalIntegral.integral_of_le hL]
    simpa only [V, one_mul, one_pow, mul_one] using scale_square_interval hL 1
      (hv.intervalIntegrable 0 L) ((hv.pow 2).intervalIntegrable 0 L)
  have hi := hJ.const_mul 20
  have hj := hV₂.const_mul (5/4)
  have hg : Integrable (fun x => A^2 * (20 * J x + 5/4 * (V x)^2)) (endMeasure L) :=
    (hi.add hj).const_mul (A^2)
  have hm : ∀ᵐ x ∂endMeasure L, (f x)^2 ≤ A^2 * (20 * J x + 5/4 * (V x)^2) := by
    filter_upwards [hb] with x hx
    rw [← sq_abs (f x)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (read_five_terms (iteratedDeriv 4 v x) (iteratedDeriv 2 v x) (deriv v x) (v x) (V x))
      (sq_nonneg _)
  have hfi : Integrable (fun x => (f x)^2) (endMeasure L) := by
    refine hg.mono' (hf.pow 2) ?_
    filter_upwards [hm] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hf).mpr hfi, (integral_mono_ae hfi hg hm).trans ?_⟩
  rw [integral_const_mul, integral_add hi hj, integral_const_mul, integral_const_mul, heq]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVb (by norm_num : (0:ℝ) ≤ 5/4)))
    (sq_nonneg _)).trans_eq (by ring)

theorem LocalControl.square_mem (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hv : Continuous v) (h₁ : MemLp (deriv v) 2 (endMeasure L))
    (h₂ : MemLp (iteratedDeriv 2 v) 2 (endMeasure L))
    (h₄ : MemLp (iteratedDeriv 4 v) 2 (endMeasure L)) :
    MemLp (scaleGap a L b v) 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (scaleGap a L b v x)^2) ≤
      100 * (gapConstant a C)^2 * (nearScale L b)^2 * jetEnergy L v := by
  obtain ⟨hm,hi⟩ := gap_square_mem (A := gapConstant a C * nearScale L b)
    (zero_le_one.trans hL) hv h₁ h₂ h₄ (scale_gap_slice_meas h hL hb hv h₁ h₂ h₄)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      H.gap_continuous h hL hb hv (Ioc_subset_Icc_self hx))
  exact ⟨hm,hi.trans_eq (by ring)⟩

theorem LocalControl.square_lip_mem (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hv : Continuous v) (h₁ : MemLp (deriv v) 2 (endMeasure L))
    (h₂ : MemLp (iteratedDeriv 2 v) 2 (endMeasure L))
    (h₄ : MemLp (iteratedDeriv 4 v) 2 (endMeasure L)) :
    MemLp (fun x => scaleGap a L b v x - scaleGap a L c v x) 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (scaleGap a L b v x - scaleGap a L c v x)^2) ≤
      100 * (gapConstant a C)^2 * (b-c)^2 * jetEnergy L v := by
  obtain ⟨hm,hi⟩ := gap_square_mem (A := gapConstant a C * |b-c|)
    (zero_le_one.trans hL) hv h₁ h₂ h₄
    ((scale_gap_slice_meas h hL hb hv h₁ h₂ h₄).sub (scale_gap_slice_meas h hL hc hv h₁ h₂ h₄))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      H.gap_lip_continuous h hL hb hc hv (Ioc_subset_Icc_self hx))
  exact ⟨hm,hi.trans_eq (by rw [mul_pow,sq_abs]; ring)⟩

#print axioms gap_square_mem
#print axioms LocalControl.square_mem
#print axioms LocalControl.square_lip_mem

end LengthGrowth.RotatingFront.Rows.Join
