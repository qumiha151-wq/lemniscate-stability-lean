import Migration.Carrier.NormalFieldSplit

/-! # One smooth matrix controls the entire error relative to the frozen Jacobi equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}
variable {V : ℝ → Jet} {w : ℝ}

theorem base_jacobi (d : RegularOn Y J) {q : CellPoint} (a : q.2.2.1 ∈ J)
    (v : Jet) (w : ℝ) :
    jac q.2.1 (reference Y q) (baseMap Y q (entries v q.2.1 w)) =
      ‖da Y q.2.2.1 q.2.2.2‖^4*w + v.J q.2.1 := by
  rw [baseMap_apply d a,plain,main_input]
  exact jacobi v _ (d.regular _ a _) _

theorem normal_action (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J) :
    ∃ R : CellPoint → RealJet →L[ℝ] ℝ, Coefficient J δ R ∧
      ∀ q ∈ region J δ, ∀ v w,
        let a := entries v q.2.1 w
        jac q.2.1 (expanded Y q) (baseMap Y q a + q.1 • driftMap Y q a) =
          ‖da Y q.2.2.1 q.2.2.2‖^4*w + v.J q.2.1 + q.1 * R q a := by
  obtain ⟨B,b,l⟩ := h.jac_coefficient r c
  have s := b.comp (base_coefficient h.base c r) c
  have m := (h.full_jac r c).comp (drift_coefficient h.base c r) c
  refine ⟨_,s.add m c,?_⟩
  intro q hq v w a
  have i : jac q.2.1 (expanded Y q) = jac q.2.1 (reference Y q) + q.1 • B q :=
    sub_eq_iff_eq_add'.mp (l q hq)
  rw [map_add,map_smul,smul_eq_mul]
  conv_lhs => lhs; rw [i]
  simp only [add_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
  rw [base_jacobi h.base hq.2 v w]
  ring

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.base_jacobi
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.normal_action
