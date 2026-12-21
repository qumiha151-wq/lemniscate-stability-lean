import Migration.Carrier.Trapping

/-! # Smooth approximation to the sign with uniform weighted derivative estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def radius (ε x : ℝ) := √(x^2 + ε^2)
def sign (ε x : ℝ) := x / radius ε x
def signD (ε x : ℝ) := ε^2 / radius ε x ^3

namespace SmoothSign
variable {ε : ℝ} (p : 0 < ε) (x : ℝ)

theorem rad_sq (ε x : ℝ) : radius ε x ^2 = x^2 + ε^2 :=
  Real.sq_sqrt (by positivity)

theorem above (ε x : ℝ) : |x| ≤ radius ε x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem over (ε x : ℝ) : ε ≤ radius ε x := by
  rw [radius,add_comm]
  exact (le_abs_self ε).trans (above x ε)

include p

theorem pos : 0 < radius ε x := p.trans_le (over ε x)
theorem nonneg : 0 ≤ signD ε x := div_nonneg (sq_nonneg _) (pow_nonneg (pos p x).le _)
theorem bounded : |sign ε x| ≤ 1 := by
  rw [sign,abs_div,abs_of_pos (pos p x)]
  exact (div_le_one (pos p x)).mpr (above _ _)

theorem d : HasDerivAt (sign ε) (signD ε x) x := by
  have a := pos p x
  have h : HasDerivAt (radius ε) (x/radius ε x) x := by
    apply ((((hasDerivAt_id' x).pow 2).add_const (ε^2)).sqrt
      (by simp only [Pi.pow_apply]; positivity)).congr_deriv
    simp only [radius,Nat.cast_ofNat,Pi.pow_apply]
    ring
  apply ((hasDerivAt_id' x).div h a.ne').congr_deriv
  simp only [signD]
  field_simp
  linear_combination rad_sq ε x

theorem small : signD ε x * x^2 ≤ ε := by
  have a := pos p x
  rw [signD,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have c := mul_le_mul (over ε x) (show x^2 ≤ radius ε x^2 by rw [rad_sq]; nlinarith)
    (sq_nonneg x) a.le
  linarith [mul_le_mul_of_nonneg_left c p.le]

theorem cube : |x|^3 ≤ sign ε x * x^3 + ε*x^2 := by
  have a := pos p x
  have v : |x| ≤ sign ε x * x + ε := by
    apply (above ε x).trans
    rw [sign,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ a]
    nlinarith [rad_sq ε x,over ε x]
  have b := mul_le_mul_of_nonneg_right v (sq_nonneg x)
  rw [pow_succ, sq_abs]
  linarith

end SmoothSign

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SmoothSign.small
#print axioms MigrationGeometry.Carrier.SmoothSign.cube
