import Migration.Carrier.CellRegularity

/-! # Size estimates for primitives on a bounded interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def area (L : ℝ) (f : ℝ → ℝ) := prim (fun s => |f s|) L

theorem area_nonneg (f : ℝ → ℝ) (h : 0 ≤ s) : 0 ≤ area s f :=
  intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _

theorem prim_le (c : Continuous f) (u : s ∈ Icc 0 t) : |prim f s| ≤ area t f := by
  apply (intervalIntegral.abs_integral_le_integral_abs u.1).trans
  exact intervalIntegral.integral_mono_interval le_rfl u.1 u.2
    (Filter.Eventually.of_forall fun r => abs_nonneg _) (c.abs.intervalIntegrable _ _)

theorem area_le_const {K : ℝ} (cf : Continuous f) (h : 0 ≤ t)
    (v : ∀ s ∈ Icc 0 t, |f s| ≤ K) : area t f ≤ t*K := by
  have e := intervalIntegral.integral_mono_on h
    (cf.abs.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable _ _) v
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact e

theorem area_mul {K : ℝ} (cg : Continuous g) (cf : Continuous f) (h : 0 ≤ t)
    (v : ∀ s ∈ Icc 0 t, |g s| ≤ K) :
    area t (fun s => g s * f s) ≤ K * area t f := by
  unfold area prim
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h ((cg.mul cf).abs.intervalIntegrable _ _)
    ((continuous_const.mul cf.abs).intervalIntegrable _ _)
  intro s u
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (v s u) (abs_nonneg _)

theorem area_three (f : ℝ → ℝ) (c : Continuous f) (q : Function.Periodic (fun s => |f s|) (2*π)) :
    area (6*π) f = 3 * area (2*π) f := by
  unfold area
  rw [show 6*π = 2*π+2*π+2*π by ring,prim_shift c.abs q,prim_shift c.abs q]
  ring

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.prim_le
#print axioms MigrationGeometry.Carrier.area_three
