import SolitonClassification.Limits.RadialSegment

/-! # The duration and direction of a radial connection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace FullTrace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : FullTrace Y W)
include a

theorem radial_bridge (l : s≤t) (z : ∀ y∈Ioo s t, W y=0)
    (j : ∀ y∈Ioo s t, 0<‖Y y‖) :
    |‖Y t‖-‖Y s‖|=t-s ∧
    ∃ v : ℂ, ‖v‖=1 ∧ ∀ x∈Icc s t, Y x=(‖Y x‖:ℂ)*v := by
  rcases l.eq_or_lt with e|l
  · subst t
    refine ⟨by simp,?_⟩
    by_cases h : Y s=0
    · exact ⟨1,norm_one,by simp [h]⟩
    refine ⟨axis Y s,axis_unit (norm_pos_iff.mpr h),?_⟩
    rw [Icc_self]
    intro x hx
    have hx' : x=s := hx
    subst x
    exact (mul_div_cancel₀ (Y s) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).symm
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr l
  obtain ⟨b,v,d,k,f⟩ := a.radial_segment (convex_Ioo s t) isOpen_Ioo hx z j
  rw [closure_Ioo l.ne] at f
  have w (y) (hy : y∈Icc s t) : ‖Y y‖=|y-b| := by
    rw [(f y hy).1,norm_mul,d,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [w t (right_mem_Icc.mpr l.le),w s (left_mem_Icc.mpr l.le)]
  by_cases a : b≤s
  · refine ⟨?_,v,d,fun y hy => ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (a.trans l.le)),abs_of_nonneg (sub_nonneg.mpr a),
        sub_sub_sub_cancel_right,abs_of_pos (sub_pos.mpr l)]
    rw [w y hy,abs_of_nonneg (sub_nonneg.mpr (a.trans hy.1)),(f y hy).1]
  have e : t≤b := le_of_not_gt fun h => k ⟨lt_of_not_ge a,h⟩
  refine ⟨?_, -v,by rw [norm_neg,d],fun y hy => ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr (l.le.trans e)),
      show -(t-b) - -(s-b)= -(t-s) by ring,abs_neg,abs_of_pos (sub_pos.mpr l)]
  rw [w y hy,abs_of_nonpos (sub_nonpos.mpr (hy.2.trans e)),(f y hy).1,Complex.ofReal_neg,neg_mul_neg]

end FullTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.FullTrace.radial_bridge
