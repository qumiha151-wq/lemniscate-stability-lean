import SolitonClassification.PhaseCoprime
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open scoped RealInnerProductSpace
namespace ClosedSimilarity.SlowStress

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A return with prescribed endpoint displacement. No derivatives, curvature
bounds or restriction on the number of traversals are needed. -/
theorem length_defect {a b z e : E} {s l d : ℝ}
    (unit : ‖e‖ = 1) (front : ‖z-a‖ ≤ s) (back : ‖b-z‖ ≤ l-s)
    (disp : d ≤ ⟪b-a, e⟫) :
    d ≤ l ∧ ‖z-a-s • e‖^2 ≤ 2*s*(l-d) ∧
    ‖b-z-(l-s) • e‖^2 ≤ 2*(l-s)*(l-d) := by
  have ps := (norm_nonneg _).trans front
  have pt := (norm_nonneg _).trans back
  have proj (v : E) : ⟪v, e⟫ ≤ ‖v‖ := by
    simpa only [unit,mul_one] using (le_abs_self _).trans (abs_real_inner_le_norm v e)
  have add : d ≤ ⟪b-z, e⟫ + ⟪z-a, e⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
    exact disp
  have aux (v : E) (r : ℝ) (hv : ‖v‖ ≤ r) (hr : r - ⟪v, e⟫ ≤ l-d) :
      ‖v-r • e‖^2 ≤ 2*r*(l-d) := by
    have rp := (norm_nonneg _).trans hv
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg rp,unit,mul_one,real_inner_smul_right]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2, mul_le_mul_of_nonneg_left hr rp]
  have A := (proj _).trans front
  have B := (proj _).trans back
  exact ⟨by linarith only [add,A,B],aux _ _ front (by linarith only [add,B]),
    aux _ _ back (by linarith only [add,A])⟩

/-- A quantitative form of the rigidity of the straight portion of the path. -/
theorem closed_return {Y : ℝ → E} {e : E} {l d arc lower upper : ℝ}
    (unit : ‖e‖ = 1) (lp : 0 ≤ l)
    (speed : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ l → ‖Y t-Y s‖ ≤ t-s)
    (disp : d ≤ ⟪Y l-Y 0, e⟫) (first : lower ≤ arc) (total : arc+l ≤ upper) :
    lower+d ≤ upper ∧ ∀ s : ℝ, 0 ≤ s → s ≤ l →
      ‖Y s-Y 0-s • e‖^2 ≤ 2*s*(upper-lower-d) ∧
      ‖Y l-Y s-(l-s) • e‖^2 ≤ 2*(l-s)*(upper-lower-d) := by
  have h (s : ℝ) (hs : 0 ≤ s) (he : s ≤ l) :=
    length_defect unit (show ‖Y s-Y 0‖ ≤ s by simpa using speed 0 s le_rfl hs he)
      (speed s l hs he le_rfl) disp
  constructor
  · linarith only [(h 0 le_rfl lp).1,first,total]
  intro s hs he
  have r : l-d ≤ upper-lower-d := by linarith only [first,total]
  exact ⟨(h s hs he).2.1.trans (mul_le_mul_of_nonneg_left r (by positivity)),
    (h s hs he).2.2.trans (mul_le_mul_of_nonneg_left r
      (mul_nonneg (by norm_num) (sub_nonneg.mpr he)))⟩

theorem straight_return {Y : ℝ → E} {e : E} {l : ℝ}
    (unit : ‖e‖ = 1)
    (speed : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ l → ‖Y t-Y s‖ ≤ t-s)
    (disp : l ≤ ⟪Y l-Y 0, e⟫) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ l) :
    Y s = Y 0 + s • e := by
  have h := ((closed_return unit (hs.trans he) speed disp (le_refl 0)
    (le_refl (0+l))).2 s hs he).1
  have h0 : ‖Y s-Y 0-s • e‖ = 0 := by
    nlinarith only [h]
  rw [norm_eq_zero,sub_eq_zero,sub_eq_iff_eq_add,add_comm] at h0
  exact h0

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.closed_return
#print axioms ClosedSimilarity.SlowStress.straight_return
