import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Quartic separation controls the square of the radial frequency distance even at negative eigenvalues -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

def radius (μ : ℝ) := Real.sqrt (Real.sqrt |μ|)

theorem radius_nn (μ : ℝ) : 0 ≤ radius μ := Real.sqrt_nonneg _

theorem radius_pow (μ : ℝ) : radius μ ^ 4 = |μ| := by
  rw [radius,show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]

theorem fourth_gap {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) :
    |x - radius μ|^2 * (x^2 + radius μ ^ 2) ≤ |x^4-μ| := by
  have y := radius_nn μ
  have a := abs_le.mpr (show -(x+radius μ) ≤ x-radius μ ∧ x-radius μ ≤ x+radius μ by
    constructor <;> linarith)
  have v : x^4 - |μ| = (x-radius μ)*(x+radius μ)*(x^2+radius μ^2) := by
    rw [← radius_pow]
    ring
  calc
    _ ≤ |x-radius μ| * (x+radius μ) * (x^2+radius μ^2) := by
      rw [sq]
      gcongr
    _ = abs (x^4 - |μ|) := by
      rw [v,abs_mul,abs_mul,abs_of_nonneg (add_nonneg hx y),
        abs_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg (radius μ)))]
    _ ≤ _ := by
      have z := abs_abs_sub_abs_le_abs_sub (x^4) μ
      rw [abs_of_nonneg (show 0 ≤ x^4 by positivity)] at z
      exact z

theorem shift_gap {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) :
    (1+|x-radius μ|)^2*(1+x)^2 ≤ 6*(1+x)^2+8*|x^4-μ| := by
  let d := |x-radius μ|
  have h : d^2 * (x^2 + radius μ^2) ≤ |x^4-μ| := fourth_gap hx μ
  have j : d^2 ≤ x^2 + radius μ^2 := by
    unfold d
    rw [sq_abs]
    nlinarith [mul_nonneg hx (radius_nn μ)]
  have l : d^4 ≤ |x^4-μ| := by
    nlinarith only [h,mul_le_mul_of_nonneg_left j (sq_nonneg d)]
  have k : d^2*x^2 ≤ |x^4-μ| := by
    nlinarith only [h,mul_nonneg (sq_nonneg d) (sq_nonneg (radius μ))]
  calc
    (1+d)^2 * (1+x)^2 ≤ (2+2*d^2)*(1+x)^2 := by
      gcongr
      nlinarith [sq_nonneg (1-d)]
    _ = 2*(1+x)^2+2*d^2*(1+x)^2 := by ring
    _ ≤ 2*(1+x)^2+2*d^2*(2+2*x^2) := by
      gcongr
      nlinarith [sq_nonneg (1-x)]
    _ ≤ _ := by nlinarith only [hx,sq_nonneg x,k,l,sq_nonneg (1-d^2),sq_nonneg d]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.radius_pow
#print axioms MigrationGeometry.Carrier.Frequency.fourth_gap
#print axioms MigrationGeometry.Carrier.Frequency.shift_gap
