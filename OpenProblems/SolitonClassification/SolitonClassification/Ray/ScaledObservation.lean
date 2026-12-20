import SolitonClassification.Ray.SampleRates

/-! # Uniform detection on every rescaled physical step -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Step

variable {x : Shot} {N s r ε : ℝ} (z : Step x N s r ε)
include z

theorem swing (wide : 1 ≤ N*r) : Swing (K x s r) (V x s r) (P x N s r) (Q x N s r) := by
  have n := z.zone.size
  have j := z.pos
  have bounds (t) (i : t ∈ Icc (0:ℝ) 1) :
      |K x s r t| ≤ 3 ∧ |V x s r t| ≤ 3 ∧ |P x N s r t| ≤ 2 ∧ |Q x N s r t| ≤ 2 := z.bounds i
  refine ⟨fun t _ => (z.rates t).1,fun t _ => (z.rates t).2.2.1,?_,?_,?_,?_⟩
  · intro t i
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ N/2) (z.zone.radius _ (z.time i)).1 2
    rw [x.normX] at h
    unfold P Q
    field_simp
    linarith only [h]
  · intro t i
    obtain ⟨a,_,c,_⟩ := bounds t i
    refine ⟨_,(z.rates t).2.1,?_⟩
    apply (abs_sub _ _).trans
    rw [abs_div,abs_neg,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0 < N/r^3)]
    have h := mul_le_mul (show N/r^3 ≤ 1 from (div_le_one (by positivity)).mpr z.space)
      c (abs_nonneg _) zero_le_one
    linarith only [pow_le_pow_left₀ (abs_nonneg _) a 3,h]
  · intro t i
    obtain ⟨a,b,c,d⟩ := bounds t i
    obtain ⟨dk,_,_,dq⟩ := z.rates t
    refine ⟨_,dk.neg.mul dq,?_⟩
    apply (abs_add_le _ _).trans
    simp only [Pi.neg_apply,abs_mul,abs_neg]
    have e := (abs_add_le _ _).trans (add_le_add
      (show |1/(N*r)| ≤ 1 by
        rw [abs_of_pos (by positivity : 0 < 1/(N*r))]
        exact (div_le_one (by positivity)).mpr wide)
      (show |K x s r t*P x N s r t| ≤ 3*2 by
        rw [abs_mul]; exact mul_le_mul a c (abs_nonneg _) (by norm_num)))
    linarith only [mul_le_mul b d (abs_nonneg _) (by norm_num),
      mul_le_mul a e (abs_nonneg _) (by norm_num)]
  · intro t i
    obtain ⟨a,_,c,d⟩ := bounds t i
    refine ⟨_,(z.rates t).2.2.1.pow 2,?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul a d (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)) h
      (by positivity) (by norm_num)]
end Step

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Step.swing
