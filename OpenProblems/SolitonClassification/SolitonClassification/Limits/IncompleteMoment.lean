import SolitonClassification.Limits.HalfRevolution
import SolitonClassification.Limits.EllipseMoments

/-! # Partial angular integrals at stress returns including arbitrary circular arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem weight_half (r : ℝ) : Function.Periodic (ovalWeight r) π := by
  intro x
  simp only [ovalWeight,cos_add_pi,sin_add_pi,neg_sq]

theorem partial_oval {r v : ℝ} (h : r=1 ∨ ∃ q : ℕ, 1≤q ∧ v=q*π) (j : ℕ) :
    (∫ x in (0:ℝ)..v, ovalWeight r x^j) = v/(2*π)*ovalMoment r j := by
  rcases h with rfl|⟨q,_,rfl⟩
  · have k (x : ℝ) : ovalWeight 1 x=1 := by
      simp only [ovalWeight,one_pow,one_mul,cos_sq_add_sin_sq,Real.sqrt_one]
    unfold ovalMoment
    simp only [k,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    rw [div_mul_cancel₀ _ (by positivity)]
  let f x := ovalWeight r x^j
  have c : Continuous f := (weight_cont _).pow _
  have d : Function.Periodic f π := (weight_half _).comp fun y => y^j
  have e : ovalMoment r j=2*∫ x in (0:ℝ)..π, f x := by
    simpa only [Nat.cast_ofNat,ovalMoment,f] using count_cycles c d 2
  rw [e,count_cycles c d];field_simp

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.partial_oval
