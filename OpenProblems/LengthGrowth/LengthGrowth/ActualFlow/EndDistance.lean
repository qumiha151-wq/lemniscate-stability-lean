import LengthGrowth.ActualFlow.EndMeas

/-! Integrability of the two-slice length error follows from the budgets for
the individual slices. Cross terms require no additional time regularity. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

variable {L : ℝ} {u v w z : ℝ → ℝ}

theorem endNorm_nonneg (L : ℝ) (f : ℝ → ℝ) : 0 ≤ endNorm L f := Real.sqrt_nonneg _

theorem EndSlice.left_le (h : EndSlice L u v) (hL : 0 ≤ L) :
    endNorm L u ≤ Real.sqrt L := by
  have hm := h.mem_left
  have hi := (memLp_two_iff_integrable_sq hm.1).mp hm
  have hh : Integrable (fun _ => (1:ℝ)) (endMeasure L) := integrable_const _
  apply Real.sqrt_le_sqrt
  refine (integral_mono_ae hi hh ?_).trans_eq ?_
  · filter_upwards [h.size] with x hx
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  · rw [endMeasure,← intervalIntegral.integral_of_le hL]
    simp

theorem endNorm_sub (hu : MemLp u 2 (endMeasure L)) (hw : MemLp w 2 (endMeasure L)) :
    endNorm L (u-w) ≤ endNorm L u + endNorm L w := by
  rw [endNorm_lp (hu.sub hw), MemLp.toLp_sub, endNorm_lp hu, endNorm_lp hw]
  exact norm_sub_le _ _

private theorem products {m a b c d : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hm₁ : a ≤ m) (hm₂ : c ≤ m) :
    (m+b+d)*(a+c+(b+d)) ≤ 2*((m+b)*(a+b) + (m+d)*(c+d)) := by
  linarith only [mul_le_mul_of_nonneg_left hm₁ hd,mul_le_mul_of_nonneg_left hm₂ hb,
    sq_nonneg (b-d),mul_nonneg hm ha,mul_nonneg hm hc,mul_nonneg ha hb,mul_nonneg hc hd]

theorem endDist_le (hL : 0 ≤ L) (hs : EndSlice L u v) (ht : EndSlice L w z) :
    endDist L u v w z ≤ 2 * (endSize L u v + endSize L w z) := by
  have a := endNorm_nonneg L u
  have b := endNorm_nonneg L v
  have c := endNorm_nonneg L w
  have d := endNorm_nonneg L z
  refine (mul_le_mul_of_nonneg_left (add_le_add (endNorm_sub hs.mem_left ht.mem_left)
    (endNorm_sub hs.mem ht.mem)) (add_nonneg (add_nonneg (Real.sqrt_nonneg L) b) d)).trans ?_
  exact products (Real.sqrt_nonneg _) a b c d (hs.left_le hL) (ht.left_le hL)

theorem endDist_integrable {L : ℝ → ℝ} {u v w z : ℝ → ℝ → ℝ}
    (hl : Measurable L) (hL : ∀ t, 2 ≤ L t)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hw : Measurable (Function.uncurry w)) (hz : Measurable (Function.uncurry z))
    (hs : ∀ᵐ t ∂half, EndSlice (L t) (u t) (v t))
    (ht : ∀ᵐ t ∂half, EndSlice (L t) (w t) (z t))
    (hi : Integrable (fun t => endSize (L t) (u t) (v t)) half)
    (hj : Integrable (fun t => endSize (L t) (w t) (z t)) half) :
    Integrable (fun t => endDist (L t) (u t) (v t) (w t) (z t)) half := by
  apply ((hi.add hj).const_mul (2:ℝ)).mono' (endDist_meas hl hu hv hw hz).aestronglyMeasurable
  filter_upwards [hs,ht] with t ha hb
  rw [Real.norm_of_nonneg (endDist_nonneg _ _ _ _ _)]
  exact endDist_le (by linarith [hL t]) ha hb

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.endDist_le
#print axioms LengthGrowth.RotatingFront.Rows.Join.endDist_integrable
