import Migration.FlowTurnLine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
open Plane.Inverse

/-- On a translating phase profile the transverse momentum cannot change
    sign. No a priori bounds at either end are needed. -/
theorem sign {G W : ℝ → ℂ} {v : ℝ}
    (k : ∀ a, G a ≠ 0) (f : ∀ a, W a = (‖G a‖^2)⁻¹ • G a)
    (d : ∀ a, HasDerivAt W (‖G a‖^2 • (v • G a - 1)) a)
    {b : ℝ} (h : 0 < (G b).im) (a : ℝ) : 0 < (W a).im := by
  have ne (z : ℝ) : W z ≠ 0 := by
    rw [f]
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (k z)))) (k z)
  let r := fun x => -v / ‖W x‖^4
  have c : Continuous W := continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  have cr : Continuous r := continuous_const.div (c.norm.pow 4)
    (fun z => pow_ne_zero 4 (norm_ne_zero_iff.mpr (ne z)))
  let p := fun z => (W z).im * Real.exp (int r z)
  have dp (z : ℝ) : HasDerivAt p 0 z := by
    have u := norm_pos_iff.mpr (k z)
    convert (Plane.im (d z)).mul ((apply_int cr z).exp) using 1 <;> try rfl
    simp only [r,f,Complex.smul_im,Complex.sub_im,Complex.one_im,smul_eq_mul,
      sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖G z‖^2)⁻¹)]
    field_simp
    ring
  have g : 0 < (W b).im := by
    have u := norm_pos_iff.mpr (k b)
    rw [f,Complex.smul_im,smul_eq_mul]
    exact mul_pos (by positivity) h
  have m : 0 < p a := by
    rw [Plane.fixed dp a,← Plane.fixed dp b]
    exact mul_pos g (Real.exp_pos _)
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp m

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.sign
