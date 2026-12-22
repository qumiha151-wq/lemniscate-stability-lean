import Migration.Carrier.Macro.AdjointUniqueness

/-! # Time primitives as admissible free-end tests -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

def prim (t : ℝ) : ℂ := ∫ s in a..t, liftPath l f s

theorem prim_cont : Continuous (prim l f) :=
  intervalIntegral.continuous_primitive (liftPath_cont l f).intervalIntegrable a

theorem prim_d (t : ℝ) : HasDerivAt (prim l f) (liftPath l f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((liftPath_cont l f).intervalIntegrable ..)
    (liftPath_cont l f).stronglyMeasurable.stronglyMeasurableAtFilter
    (liftPath_cont l f).continuousAt

def startTest : Paths a b :=
  ⟨fun t => prim l f t, (prim_cont l f).comp continuous_subtype_val⟩

theorem startTest_apply (t : Icc a b) : startTest l f t = prim l f t := rfl

theorem startTest_evolves : Evolves (startTest l f) (incl a b f) :=
  evolves_of_deriv (startTest_apply l f) (fun t => (liftPath_eq l f t).symm)
    (prim_d l f) (liftPath_cont l f)

theorem prim_bound {s t : ℝ} : ‖prim l f t - prim l f s‖ ≤ ‖f‖ * |t-s| := by
  have v := liftPath_cont l f
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (v.intervalIntegrable a s) (v.intervalIntegrable s t),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => liftPath_le l f x

theorem test_bound : ‖startTest l f‖ ≤ (b-a)*‖f‖ := by
  apply path_bound (mul_nonneg (sub_nonneg.mpr l) (norm_nonneg _))
  intro t
  rw [startTest_apply]
  have w := prim_bound l f (s:=a) (t:=t)
  rw [show prim l f a = 0 by simp [prim],sub_zero,abs_of_nonneg
    (sub_nonneg.mpr t.property.1),mul_comm] at w
  exact w.trans (mul_le_mul_of_nonneg_right (sub_le_sub t.property.2 le_rfl)
    (norm_nonneg _))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.startTest_evolves
#print axioms MigrationGeometry.Carrier.Macro.test_bound
