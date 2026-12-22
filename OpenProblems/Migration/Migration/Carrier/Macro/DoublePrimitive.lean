import Migration.Carrier.Macro.BackwardsTest

/-! # A continuous triangular kernel for two successive primitives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

def triangle : C(ℝ,Paths a b) :=
  ContinuousMap.curry ⟨fun z => prim l g z.2 - prim l g (min z.1 z.2),
    ((prim_cont l g).comp (continuous_subtype_val.comp continuous_snd)).sub
      ((prim_cont l g).comp (continuous_fst.min (continuous_subtype_val.comp continuous_snd)))⟩

theorem triangle_apply (s : ℝ) (t : Icc a b) :
    triangle l g s t = prim l g t - prim l g (min s t) := rfl

theorem triangle_bound (s : Icc a b) : ‖triangle l g s‖ ≤ (b-a)*‖g‖ := by
  refine path_bound (mul_nonneg (sub_nonneg.mpr l) (norm_nonneg _)) fun t => ?_
  rw [triangle_apply,mul_comm]
  apply (prim_bound l g).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right ..))]
  exact mul_le_mul_of_nonneg_left (sub_le_sub t.property.2
    (le_min s.property.1 t.property.1)) (norm_nonneg _)

theorem short_triangle (t : ℝ) :
    (∫ s in a..t, liftPath l f s * (prim l g t - prim l g s)) =
    ∫ s in a..t, prim l f s * liftPath l g s := by
  rw [test_ibp]
  have c := liftPath_cont l f
  simp_rw [mul_sub]
  have j : Continuous (fun s => liftPath l f s * prim l g t) := c.mul continuous_const
  have k : Continuous (fun s => liftPath l f s * prim l g s) := c.mul (prim_cont l g)
  rw [intervalIntegral.integral_sub (j.intervalIntegrable ..) (k.intervalIntegrable ..),
    intervalIntegral.integral_mul_const]
  rfl

theorem triangle_cont : Continuous (fun s => liftPath l f s • triangle l g s) :=
  (liftPath_cont l f).smul (triangle l g).continuous

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.short_triangle
#print axioms MigrationGeometry.Carrier.Macro.triangle_bound
