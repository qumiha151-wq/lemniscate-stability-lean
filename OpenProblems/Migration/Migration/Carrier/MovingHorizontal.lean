import Migration.Carrier.MovingDerivative

/-! # The exact physical horizontal differential with smooth bounded error operators -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem differential (g : Follows Y J) :
    ∃ B : CellPoint → Fields →L[ℝ] ℝ, Coefficient J δ B ∧ Coefficient J δ (sensitive Y) ∧
      Coefficient J δ (higher Y) ∧
      ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J → ∀ x U,
      (∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) →
      let p := (e,x,slowTime e τ,e*x)
      HasDerivAt (fun s => weighted (perturb (track Y e) (lift U) s) τ x)
        (symbol e x (sample Y p).z (sample Y p).a (da U τ x) (da (da U) τ x) (dt U τ x) +
          e^2 * sensitive Y p (da U τ x/drift) +
          e * B p (secondTime (da (da U) τ x) (dt U τ x)) +
          higher Y p (extra U τ x)) 0 := by
  obtain ⟨B,v,l⟩ := h.jac_coefficient r c
  refine ⟨B,v,h.sensitive r c,higher_coefficient h r c,?_⟩
  intro e he b τ ht x U d p
  have a := h.track_d r g he b ht (H := lift U) (lift_smooth (smooth_slice d)) (lift_d (d x))
  rw [split_exact h r he ht d x,l p ⟨he,ht⟩] at a
  exact a

def scaleLoss (U : ℝ → ℝ → ℂ) (e τ x : ℝ) :=
  e^2*‖da U τ x/drift‖ + |e| * max ‖da (da U) τ x/drift‖ ‖dt U τ x‖

theorem error (g : Follows Y J) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J → ∀ x U,
      (∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) →
      let p := (e,x,slowTime e τ,e*x)
      |linear (track Y e) (lift U) τ x -
        symbol e x (sample Y p).z (sample Y p).a (da U τ x) (da (da U) τ x) (dt U τ x)| ≤
        C * (scaleLoss U e τ x + ‖extra U τ x‖) := by
  obtain ⟨L,i,l⟩ := h.low_bound r c
  obtain ⟨M,_,m⟩ := (higher_coefficient h r c).bound
  refine ⟨max L M,i.trans_le (le_max_left ..),?_⟩
  intro e he b τ ht x U d p
  have hp : p ∈ region J δ := ⟨he,ht⟩
  have w := l p hp b (da U τ x) (da (da U) τ x) (dt U τ x)
  have u : 0 ≤ scaleLoss U e τ x := by unfold scaleLoss; positivity
  have a := ((higher Y p).le_opNorm (extra U τ x)).trans
    (mul_le_mul_of_nonneg_right ((m p hp b).trans (le_max_right L M)) (norm_nonneg _))
  rw [linear,h.base.track_fields g b ht,lift_fields d x,map_add,add_sub_right_comm,mul_add]
  apply (abs_add_le _ _).trans
  refine add_le_add (w.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) u)) ?_
  rw [higher,ContinuousLinearMap.comp_apply,matrix_apply] at a
  exact a

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.differential
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.error
