import SolitonClassification.Limits.GlobalPhase

/-! # A clock with a strictly positive speed floor covers the real line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem real_clock {f v : ℝ → ℝ} {c : ℝ} (d : ∀ t, HasDerivAt f (v t) t)
    (i : 0<c) (h : ∀ x, c≤v x) : ∃ g : ℝ ≃o ℝ, ∀ t, g t=f t := by
  have a : Differentiable ℝ f := fun t => (d t).differentiableAt
  have k (t : ℝ) : c≤deriv f t := (h t).trans_eq (d t).deriv.symm
  have m : StrictMono f := strictMono_of_deriv_pos fun t => i.trans_le (k t)
  have b : Function.Surjective f := by
    intro y
    let t := |y-f 0|/c
    have j : 0≤t := div_nonneg (abs_nonneg _) i.le
    have w := mul_sub_le_image_sub_of_le_deriv a k j
    have u := mul_sub_le_image_sub_of_le_deriv a k (neg_nonpos.mpr j)
    have p : c*t=|y-f 0| := mul_div_cancel₀ _ i.ne'
    rw [sub_zero,p] at w
    rw [sub_neg_eq_add,zero_add,p] at u
    obtain ⟨x,_,r⟩ := intermediate_value_Icc (neg_le_self j) a.continuous.continuousOn
      (show y∈Icc (f (-t)) (f t) from
        ⟨by linarith [neg_le_abs (y-f 0)],by linarith [le_abs_self (y-f 0)]⟩)
    exact ⟨x,r⟩
  exact ⟨StrictMono.orderIsoOfSurjective f m b,fun _ => rfl⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.real_clock
