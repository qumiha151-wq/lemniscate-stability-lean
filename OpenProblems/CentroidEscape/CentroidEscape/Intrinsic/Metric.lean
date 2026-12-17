import CentroidEscape.Intrinsic.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The four moving coordinates and the skew cancellation. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

def sq4 (a b c d : ℝ) := a^2+b^2+c^2+d^2

def cost (k f g : ℝ) := (49:ℝ)/48+((2-3/4*k^2)^2+f^2+g^2)/12

/-- The graph of nonzero interactions has a triangle. The estimate
on its edges follows from a sum of squares. -/
theorem four_products (a b c d : ℝ) :
    3*((a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2) ≤ (sq4 a b c d)^2 := by
  unfold sq4
  have t : 0 ≤ (a^2-(b^2+d^2))^2+(a^2-c^2)^2+((b^2+d^2)-c^2)^2+6*(c*d)^2 := by
    positivity
  linear_combination t / 2

theorem cross_bound (a b c d A G F : ℝ) :
    A*(a*b)+G*(a*c)-F*(a*d)+(1/2)*(b*c) ≤
      (49/48+(A^2+G^2+F^2)/12) * sq4 a b c d := by
  let m := sq4 a b c d
  have hm : 0 ≤ m := by unfold m sq4; positivity
  rcases hm.eq_or_lt with he|he
  · unfold m sq4 at he
    have ha : a = 0 := by nlinarith only [he,sq_nonneg b,sq_nonneg c,sq_nonneg d]
    have hb : b = 0 := by nlinarith only [he,sq_nonneg a,sq_nonneg c,sq_nonneg d]
    have hc : c = 0 := by nlinarith only [he,sq_nonneg a,sq_nonneg b,sq_nonneg d]
    have hd : d = 0 := by nlinarith only [he,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    simp [ha,hb,hc,hd,sq4]
  apply le_of_mul_le_mul_left _ he
  have t : 0 ≤ (A*m-6*a*b)^2+(G*m-6*a*c)^2+(F*m+6*a*d)^2+
      (1/2*m-6*b*c)^2 := by positivity
  have w := four_products a b c d
  change _ ≤ m^2 at w
  change _ ≤ m * (_ * m)
  linear_combination t/12 + w

abbrev FourVec := Fin 4 → ℝ
def energy (e : FourVec) := sq4 (2*e 0) (e 1) (2*e 2) (2*e 3)
def pairing (e d : FourVec) :=
  4*e 0*d 0 + e 1*d 1 + 4*e 2*d 2 + 4*e 3*d 3

theorem energy_nonneg (e : FourVec) : 0 ≤ energy e := by unfold energy sq4; positivity

theorem energy_lower (e : FourVec) (i : Fin 4) : e i ^ 2 ≤ energy e := by
  unfold energy sq4
  fin_cases i <;> norm_num <;>
    linarith! only [sq_nonneg (e 0),sq_nonneg (e 1),sq_nonneg (e 2),sq_nonneg (e 3)]

theorem coord_bound {e : FourVec} {r : ℝ} (h : energy e ≤ r^2) (hr : 0 ≤ r)
    (i : Fin 4) : |e i| ≤ r :=
  le_of_sq_le_sq (by rw [sq_abs]; exact (energy_lower e i).trans h) hr

theorem norm_bound {e : FourVec} {r : ℝ} (h : energy e ≤ r^2) (hr : 0 ≤ r) :
    ‖e‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  exact fun i => by simpa only [Real.norm_eq_abs] using coord_bound h hr i

theorem forcing_bound (e z : FourVec) {r : ℝ} (h : energy e ≤ r^2) (hr : 0 ≤ r) :
    pairing e z ≤ 13*r*‖z‖ := by
  have f (i : Fin 4) : e i*z i ≤ r*‖z‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (coord_bound h hr i)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i) (abs_nonneg _) hr
  unfold pairing
  linarith only [f 0,f 1,f 2,f 3,mul_nonneg hr (norm_nonneg z)]

def action (k f g : ℝ) (e : FourVec) : FourVec :=
  ![e 1,e 2-3/2*k^2*e 0,g*e 0+k*e 3,-f*e 0-k*e 2]

theorem linear_cost (k f g : ℝ) (e : FourVec) :
    pairing e (action k f g e) ≤ cost k f g * energy e := by
  have h := cross_bound (2*e 0) (e 1) (2*e 2) (2*e 3) (2-3/4*k^2) g f
  simp only [pairing,action,Matrix.cons_val_zero,Matrix.cons_val_one]
  change 4*e 0*e 1 + e 1*(e 2-3/2*k^2*e 0) +
      4*e 2*(g*e 0+k*e 3) + 4*e 3*(-f*e 0-k*e 2) ≤ _
  unfold cost energy
  linear_combination h

theorem energy_derivative {e : ℝ → FourVec} {t : ℝ} {d : FourVec}
    (he : HasDerivAt e d t) :
    HasDerivAt (fun u => energy (e u)) (2*pairing (e t) d) t := by
  have h := hasDerivAt_pi.mp he
  apply ((((((h 0).const_mul 2).pow 2).add ((h 1).pow 2)).add
    (((h 2).const_mul 2).pow 2)).add
    (((h 3).const_mul 2).pow 2)).congr_deriv
  unfold pairing
  ring

end

end CentroidEscape.Intrinsic
