import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 500000

private theorem right_root (p : ℂ) (hp : p.im ≠ 0) :
    ∃ b : ℂ, 0 < b.re ∧ b^2 = p := by
  obtain ⟨q,hq⟩ : ∃ q : ℂ, q^2 = p := ⟨_,Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  rcases lt_trichotomy 0 q.re with h|h|h
  · exact ⟨q,h,hq⟩
  · exact (hp (by rw [← hq,sq]; simp [← h])).elim
  · exact ⟨-q,by simpa,by rwa [neg_sq]⟩

/-- The two decaying exponentials have independent even traces. -/
theorem decaying_roots {z : ℂ} (hz : -(1/4) ≤ z.re) :
    ∃ b c : ℂ, 0 < b.re ∧ 0 < c.re ∧ b^2 ≠ c^2 ∧
      b^4 + 5/2*b^2 + 2 + z = 0 ∧ c^4 + 5/2*c^2 + 2 + z = 0 := by
  obtain ⟨q,hq⟩ : ∃ q : ℂ, q^2 = -7/16-z := ⟨_,Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hn : q.im ≠ 0 := by
    intro h
    have t := congrArg Complex.re hq
    rw [sq] at t
    norm_num [Complex.mul_re,h] at t
    nlinarith [sq_nonneg q.re]
  obtain ⟨b,hb,eb⟩ := right_root (-5/4+q) (by norm_num; exact hn)
  obtain ⟨c,hc,ec⟩ := right_root (-5/4-q) (by norm_num; exact hn)
  refine ⟨b,c,hb,hc,?_,?_,?_⟩
  · rw [eb,ec]
    intro eq
    have t := congrArg Complex.im eq
    norm_num at t
    exact hn (by linarith)
  · rw [show b^4 = (b^2)^2 by ring,eb]
    linear_combination hq
  · rw [show c^4 = (c^2)^2 by ring,ec]
    linear_combination hq

theorem even_traces (a b c : ℂ) (h : b^2 ≠ c^2) :
    ∃ u v : ℂ, 1+u+v=0 ∧ a^2+u*b^2+v*c^2=0 := by
  have hn := sub_ne_zero.mpr h
  refine ⟨(c^2-a^2)/(b^2-c^2),(a^2-b^2)/(b^2-c^2),?_,?_⟩ <;> field_simp <;> ring

theorem positive_symbol {z : ℂ} (hz : -(1/4) ≤ z.re) (t : ℝ) :
    (t:ℂ)^4 + 5/2*(t:ℂ)^2 + 2 + z ≠ 0 := by
  intro h
  have p := congrArg Complex.re h
  norm_num [pow_succ,Complex.mul_re,Complex.mul_im] at p
  nlinarith [sq_nonneg t, sq_nonneg (t^2)]

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.decaying_roots
