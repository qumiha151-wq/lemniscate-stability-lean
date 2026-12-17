import LengthGrowth.Winding.Frame

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex
open LengthGrowth.RotatingFront

/-- A front with a finite transition and a circular end. -/
structure RoundEnd (K : ℝ → ℝ) (P : ℝ → ℂ) (C : ℝ) : Prop extends Body K P where
  one : 1 ≤ C
  tail : ∀ s, 0 ≤ s → ‖P s + I‖ ≤ C * Real.exp (-(1/8)*s)
  curve : ∀ s, 0 ≤ s → |K s - 1| ≤ C * Real.exp (-(1/8)*s)

variable {a : Profile}

def factor (a : Profile) : ℂ := 1/2 - (a.w:ℂ)*I

def body (a : Profile) (s : ℝ) := (factor a)⁻¹ * ((a.G s:ℂ) - (a.F s:ℂ)*I)

theorem body_law (ha : Matching.Front a) : Body a.k (body a) := by
  refine ⟨by simp [body,ha.origin.2.1,ha.origin.2.2], fun s => ?_⟩
  apply (((a.dG s).ofReal_comp.sub ((a.dF s).ofReal_comp.mul_const I)).const_mul
    ((factor a)⁻¹)).congr_deriv
  simp only [body]
  push_cast
  have h : factor a ≠ 0 := a.D_ne
  field_simp
  unfold factor
  linear_combination -2 * (a.k s:ℂ) * (a.F s:ℂ) * I_sq

theorem gap_identity (a : Profile) (s : ℝ) :
    body a s + I = (factor a)⁻¹ * (((a.G s + a.w:ℝ):ℂ) - ((a.F s-1/2:ℝ):ℂ)*I) := by
  have h : factor a ≠ 0 := a.D_ne
  unfold body
  push_cast
  field_simp
  unfold factor
  linear_combination -2 * (a.w:ℂ) * I_sq

theorem round_end (ha : Matching.Front a) : ∃ C, RoundEnd a.k (body a) C := by
  obtain ⟨b,hb⟩ := ha.decay_from_zero
  have bp : 0 ≤ b := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
  refine ⟨1 + b + ‖(factor a)⁻¹‖ * (b+b),body_law ha,?_,?_,?_⟩
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right bp) (by positivity)
  · intro s hs
    have g := (Matching.coord _ 3).trans (hb s hs)
    change |a.G s - -a.w| ≤ _ at g
    rw [sub_neg_eq_add] at g
    have f : |a.F s - 1/2| ≤ _ := (Matching.coord _ 2).trans (hb s hs)
    rw [gap_identity,norm_mul]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (add_le_add g f) (norm_nonneg _)).trans
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.exp_pos _).le
  · intro s hs
    have k : |a.k s - 1| ≤ _ := (Matching.coord _ 0).trans (hb s hs)
    exact k.trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity))
        (Real.exp_pos _).le)

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.body_law
#print axioms LengthGrowth.Winding.gap_identity
#print axioms LengthGrowth.Winding.round_end
