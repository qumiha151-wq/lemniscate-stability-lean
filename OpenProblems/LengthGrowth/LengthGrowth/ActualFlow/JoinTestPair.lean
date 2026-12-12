import LengthGrowth.ActualFlow.JoinTestLift
import LengthGrowth.ActualFlow.JoinTest
import LengthGrowth.ActualFlow.JoinWeak

/-! The two moving tests lift to compactly supported C¹ paths in H.
The support statements retain the true moving endpoint. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

structure Lifted (f g : ℝ → ℝ → ℂ) where
  F : ℝ → H
  smooth : ContDiff ℝ 1 F
  support : HasCompactSupport F
  repr : ∀ t, (⇑(F t) =ᵐ[half] f t) ∧ (⇑(deriv F t) =ᵐ[half] g t)

namespace Test

variable {a w : ℝ} (z : Test a w)

theorem left_past (t x : ℝ) (ht : t ≤ 0) : z.left t x = 0 ∧ z.dleft t x = 0 := by
  obtain ⟨hf, hd⟩ := z.off t x (Or.inl ht)
  simp [left, dleft, dt, hf, hd]

theorem right_past (t x : ℝ) (ht : t ≤ 0) : z.right t x = 0 ∧ z.dright t x = 0 := by
  obtain ⟨hf, hd⟩ := z.off t (lengthAt a w t - x) (Or.inl ht)
  simp [right, dright, dt, dx, hf, hd]

theorem left_far (t x : ℝ) (hx : lengthAt a w t ≤ x) :
    z.left t x = 0 ∧ z.dleft t x = 0 := by
  obtain ⟨hf, hd⟩ := z.off t x (Or.inr (Or.inr (Or.inr hx)))
  simp [left, dleft, dt, hf, hd]

theorem right_far (t x : ℝ) (hx : lengthAt a w t ≤ x) :
    z.right t x = 0 ∧ z.dright t x = 0 := by
  obtain ⟨hf, hd⟩ := z.off t (lengthAt a w t - x) (Or.inr (Or.inr (Or.inl (sub_nonpos.mpr hx))))
  simp [right, dright, dt, dx, hf, hd]

theorem both (ha : 1 ≤ a) (hw : 0 ≤ w) :
    Nonempty (Lifted z.left z.dleft) ∧ Nonempty (Lifted z.right z.dright) := by
  let M := max z.M (a + w*z.M)
  have hx (t x : ℝ) (h : M ≤ x) : t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ a + w*z.M ≤ x :=
    Or.inr (Or.inr (Or.inr ((le_max_right _ _).trans h)))
  have ht (t x : ℝ) (h : M ≤ |t|) : t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ a + w*z.M ≤ x := by
    rcases le_total t 0 with he | he
    · exact Or.inl he
    rw [abs_of_nonneg he] at h
    exact Or.inr (Or.inl ((le_max_left _ _).trans h))
  obtain ⟨F, hf, hs, he⟩ := lift_test (z.left_cont ha hw) (z.dleft_cont ha hw)
    (z.left_deriv ha hw) (fun t x h => z.left_off hw t x (hx t x h))
    (fun t x h => (z.left_off hw t x (ht t x h)).1)
  obtain ⟨G, hg, hs', he'⟩ := lift_test (z.right_cont ha hw) (z.dright_cont ha hw)
    (z.right_deriv ha hw) (fun t x h => z.right_off hw t x (hx t x h))
    (fun t x h => (z.right_off hw t x (ht t x h)).1)
  exact ⟨⟨F, hf, hs, he⟩, ⟨G, hg, hs', he'⟩⟩

end Test
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.left_past
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.right_past
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.left_far
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.right_far
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.both

