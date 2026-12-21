import Migration.Carrier.TranslationColumns

/-! # The slow first derivative has a quadratic error, the other two only need one power -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
open Horizontal

theorem secondTime_norm (j w : ℂ) :
    ‖secondTime j w‖ = max ‖j/drift‖ ‖w‖ := by
  simp [secondTime,Prod.norm_def]

theorem Control.low_bound (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ region J δ, p.1 ≠ 0 → ∀ a j w,
      |jac p.2.1 (expanded Y p) (low a j w) -
        symbol p.1 p.2.1 (sample Y p).z (sample Y p).a a j w| ≤
        C*(p.1^2*‖a/drift‖ + |p.1| * max ‖j/drift‖ ‖w‖) := by
  obtain ⟨A,B,d,k,y⟩ := h.low_factors r c
  obtain ⟨L,i,l⟩ := d.bound
  obtain ⟨M,_,m⟩ := k.bound
  let C := max L M
  refine ⟨C,i.trans_le (le_max_left ..),?_⟩
  intro p hp v a j w
  have f : ‖A p‖ ≤ C := (l _ hp v).trans (le_max_left ..)
  have g : ‖B p‖ ≤ C := (m _ hp v).trans (le_max_right ..)
  rw [y p hp,add_assoc,add_sub_cancel_left,← secondTime_norm,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg p.1),
    mul_left_comm C (p.1^2),mul_left_comm C |p.1|]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right f (norm_nonneg _))) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (((B p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right g (norm_nonneg _))) (abs_nonneg _))

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.secondTime_norm
#print axioms MigrationGeometry.Carrier.Modulation.Control.low_bound
