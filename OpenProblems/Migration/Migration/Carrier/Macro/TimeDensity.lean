import Migration.Carrier.Macro.TimeKernel

/-! # Continuous density of a linear functional after two time integrations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

abbrev Form (a b : ℝ) := Paths a b →L[ℂ] ℂ

variable (S : Form a b)

def density : Paths a b :=
  ⟨fun t => S (triangle l g t),
    S.continuous.comp ((triangle l g).continuous.comp continuous_subtype_val)⟩

theorem density_bound : ‖density l g S‖ ≤ ‖S‖*((b-a)*‖g‖) := by
  refine path_bound (mul_nonneg (norm_nonneg S) (mul_nonneg (sub_nonneg.mpr l)
    (norm_nonneg _))) fun t => ?_
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (triangle_bound l g t)
    (norm_nonneg S))

theorem density_test :
    test l f (density l g S) = S (startTest l (startTest l f * g)) := by
  rw [test_integral l _ _ (v:=fun t => S (triangle l g t))
    (fun t => (liftPath_eq l f t).symm) (fun _ => rfl),← double_integral,
    ← S.intervalIntegral_comp_comm ((triangle_cont l f g).intervalIntegrable ..)]
  simp only [map_smul,smul_eq_mul]

theorem density_sum {I : Type*} {S : I → Form a b} {g : I → Paths a b}
    (s : Summable fun i => ‖S i‖*‖g i‖) :
    Summable (fun i => ‖density l (g i) (S i)‖) := by
  apply (s.mul_left (b-a)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  exact (density_bound l (g i) (S i)).trans_eq (by ring)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.density_test
#print axioms MigrationGeometry.Carrier.Macro.density_sum
