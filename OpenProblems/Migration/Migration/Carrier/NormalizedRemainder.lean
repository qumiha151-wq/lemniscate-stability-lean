import Migration.Carrier.NormalizedOperator

/-! # Normalize the Jacobi remainder and keep the extra step on the sensitive column -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} {δ : ℝ} {R : CellPoint → F}

theorem Coefficient.scalar {f : CellPoint → ℝ} (a : Coefficient J δ f)
    (b : Coefficient J δ R) (c : IsCompact J) :
    Coefficient J δ (fun p => f p • R p) := by
  have d : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (fun y => f y • R y) p :=
    fun p hp => (a.smooth _ hp).smul (b.smooth _ hp)
  refine ⟨d,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => d p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e he v t ht y x
    simp only [a.fast e he v t ht y x,b.fast e he v t ht y x]
  · intro e he v t ht x y
    simp only [a.slow e he v t ht x y,b.slow e he v t ht x y]

theorem step_coefficient (c : IsCompact J) : Coefficient J δ (@Prod.fst ℝ (ℝ × ℝ × ℝ)) :=
  coefficient_mk c (fun _ _ => contDiffAt_fst)
    (fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)

def speedPower (Y : ℝ → ℝ → ℂ) (q : CellPoint) := (‖(sample Y q).z‖^4)⁻¹

variable {Y : ℝ → ℝ → ℂ} (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem Control.power : Coefficient J δ (speedPower Y) := by
  apply coefficient_mk c
  · intro q hq
    have u : (sample Y q).z ≠ 0 := h.base.regular _ hq.2 _
    exact (((h.base.sample_smooth (p := q) hq.2).z.norm ℝ u).pow 4).inv
      (pow_ne_zero 4 (norm_ne_zero_iff.mpr u))
  exact fun e => (r.repeats e).comp (fun D => (‖D.z‖^4)⁻¹)

theorem Control.normalized_coefficient : Coefficient J δ (original Y) := by
  unfold original
  simpa only [speedPower,smul_smul,sq] using
    ((h.power r c).scalar (h.full_jac r c) c).add
    ((step_coefficient c).scalar ((step_coefficient c).scalar (h.adjustment r c) c) c) c

theorem Control.normalize_error :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ region J δ, p.1 ≠ 0 →
      ‖original Y p - speedPower Y p • jac p.2.1 (expanded Y p)‖ ≤ C*p.1^2 := by
  obtain ⟨C,v,w⟩ := (h.adjustment r c).bound
  refine ⟨C,v,?_⟩
  intro p hp b
  rw [original,speedPower,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg p.1),mul_comm]
  exact mul_le_mul_of_nonneg_right (w p hp b) (sq_nonneg _)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Coefficient.scalar
#print axioms MigrationGeometry.Carrier.Modulation.Control.power
#print axioms MigrationGeometry.Carrier.Modulation.Control.normalized_coefficient
#print axioms MigrationGeometry.Carrier.Modulation.Control.normalize_error
