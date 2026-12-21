import Migration.Carrier.OriginalHorizontal

/-! # The unweighted Jacobi equation with one explicit smooth periodic error coefficient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem normalized :
    ∃ R : CellPoint → RealJet →L[ℝ] ℝ, Coefficient J δ R ∧
      ∀ q ∈ region J δ, ∀ v w,
        let a := entries v q.2.1 w
        original Y q (baseMap Y q a + q.1 • driftMap Y q a) =
          w + speedPower Y q * v.J q.2.1 + q.1 * R q a := by
  obtain ⟨A,f,m⟩ := normal_action h r c
  have s := (base_coefficient h.base c r (δ := δ)).add
    ((step_coefficient c).scalar (drift_coefficient h.base c r) c) c
  have l := (h.adjustment r c).comp s c
  refine ⟨_,((h.power r c).scalar f c).add ((step_coefficient c).scalar l c) c,?_⟩
  intro q hp v w a
  have u : (sample Y q).z ≠ 0 := h.base.regular _ hp.2 _
  have z : da Y q.2.2.1 q.2.2.2 = (sample Y q).z := rfl
  have p := norm_pos_iff.mpr u
  rw [original,add_apply,smul_apply,smul_apply,m q hp v w,z]
  simp only [speedPower,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  rw [mul_add,mul_add,inv_mul_cancel_left₀ (pow_ne_zero 4 p.ne'),map_add,map_smul,smul_eq_mul]
  ring

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.normalized
