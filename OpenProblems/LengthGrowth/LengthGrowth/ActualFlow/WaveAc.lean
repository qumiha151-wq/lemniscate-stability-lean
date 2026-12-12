import LengthGrowth.ActualFlow.ArcRemainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Absolute continuity and almost-everywhere differentiation of the endpoint phase. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

theorem phase_ac {R : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    AbsolutelyContinuousOnInterval (phase R f) 0 R := by
  have eq : phase R f = -(fun x => ∫ r in R..x, f r) := by
    funext x
    rw [phase, Pi.neg_apply, intervalIntegral.integral_symm]
  rw [eq]
  exact (hf.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg

theorem phase_deriv_ae {R : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    ∀ᵐ x : ℝ, x ∈ uIcc 0 R → HasDerivAt (phase R f) (-f x) x := by
  have eq : phase R f = -(fun x => ∫ r in R..x, f r) := by
    funext x
    rw [phase, Pi.neg_apply, intervalIntegral.integral_symm]
  rw [eq]
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx
  exact fun h => (hx h R right_mem_uIcc).neg

theorem ac_contraction {a b : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (g : ℝ → ℝ) (hg : ∀ s t, |g s - g t| ≤ |s - t|) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hf ε hε
  refine ⟨δ,hδ,fun E hE h => lt_of_le_of_lt ?_ (he E hE h)⟩
  apply Finset.sum_le_sum
  intro i _
  simp only [Real.dist_eq]
  exact hg _ _

#print axioms phase_ac
#print axioms phase_deriv_ae
#print axioms ac_contraction

end LengthGrowth.RotatingFront.Rows.Join
