import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The fundamental system of the normal equation and its cancellation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
/-- Semiaxes, both strictly positive.  The tangent before normalization
is (a cos q,b sin q).  There is no constraint on the aspect ratio. -/
structure Oval where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace Oval
variable (E : Oval) (q : ℝ)
def d := E.a*E.b
def X := E.a*cos q
def Y := E.b*sin q
def U := -E.a*sin q
def V := E.b*cos q
def M := E.X q^2+E.Y q^2
def D := √(E.M q)
def D₁ := (E.X q*E.U q+E.Y q*E.V q)/E.D q
def X₀ := E.X q/E.D q
def Y₀ := E.Y q/E.D q
def r := E.d/(E.D q)^2
def Q := 1+3*(E.r q)^2

theorem positive : 0 < E.d := mul_pos E.ha E.hb
theorem area : E.X q*E.V q - E.Y q*E.U q = E.d := by
  unfold X Y U V d
  linear_combination E.a*E.b * sin_sq_add_cos_sq q
theorem posM : 0 < E.M q := by
  unfold M
  by_cases x : E.X q = 0
  · have y : E.Y q ≠ 0 := by
      intro e
      have k := E.area q
      rw [x,e,zero_mul,zero_mul,sub_zero] at k
      exact E.positive.ne k
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero y)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero x) (sq_nonneg _)
theorem pos : 0 < E.D q := sqrt_pos.2 (E.posM q)
theorem nz : E.D q ≠ 0 := (E.pos q).ne'
theorem square : E.D q^2 = E.X q^2 + E.Y q^2 := Real.sq_sqrt (E.posM q).le
theorem unit : E.X₀ q^2 + E.Y₀ q^2 = 1 := by
  have h := E.nz q
  unfold X₀ Y₀
  field_simp
  linarith [E.square q]

theorem dx : HasDerivAt E.X (E.U q) q := by
  apply ((hasDerivAt_cos q).const_mul E.a).congr_deriv
  unfold U; ring
theorem dy : HasDerivAt E.Y (E.V q) q := (hasDerivAt_sin q).const_mul E.b
theorem du : HasDerivAt E.U (-E.X q) q := by
  apply ((hasDerivAt_sin q).const_mul (-E.a)).congr_deriv
  unfold X; ring
theorem dv : HasDerivAt E.V (-E.Y q) q := by
  apply ((hasDerivAt_cos q).const_mul E.b).congr_deriv
  unfold Y; ring
theorem dD : HasDerivAt E.D (E.D₁ q) q := by
  have m := (((E.dx q).pow 2).add ((E.dy q).pow 2)).sqrt (E.posM q).ne'
  apply m.congr_deriv
  unfold D₁ D M
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

theorem diffX : HasDerivAt E.X₀ (-E.r q*E.Y₀ q) q := by
  apply ((E.dx q).div (E.dD q) (E.nz q)).congr_deriv
  have h := E.nz q
  unfold D₁ r Y₀
  field_simp
  linear_combination E.U q * E.square q - E.Y q * E.area q
theorem diffY : HasDerivAt E.Y₀ (E.r q*E.X₀ q) q := by
  apply ((E.dy q).div (E.dD q) (E.nz q)).congr_deriv
  have h := E.nz q
  unfold D₁ r X₀
  field_simp
  linear_combination E.V q * E.square q + E.X q * E.area q

theorem dr : HasDerivAt E.r (-2*E.r q*E.D₁ q/E.D q) q := by
  apply ((hasDerivAt_const q E.d).div ((E.dD q).pow 2) (pow_ne_zero 2 (E.nz q))).congr_deriv
  have h := E.nz q
  simp only [r,Pi.pow_apply]
  field_simp
  ring

theorem contD : Continuous E.D := continuous_iff_continuousAt.mpr fun _ => (E.dD _).continuousAt
theorem contX : Continuous E.X₀ := continuous_iff_continuousAt.mpr fun _ => (E.diffX _).continuousAt
theorem contY : Continuous E.Y₀ := continuous_iff_continuousAt.mpr fun _ => (E.diffY _).continuousAt
theorem contR : Continuous E.r := continuous_iff_continuousAt.mpr fun _ => (E.dr _).continuousAt
theorem contQ : Continuous E.Q := continuous_const.add (continuous_const.mul (E.contR.pow 2))
theorem perD : Function.Periodic E.D (2*π) := by
  intro x; simp [D,M,X,Y,cos_add_two_pi,sin_add_two_pi]
theorem perX : Function.Periodic E.X₀ (2*π) := by
  intro x; simp [X₀,X,E.perD x,cos_add_two_pi]
theorem perY : Function.Periodic E.Y₀ (2*π) := by
  intro x; simp [Y₀,Y,E.perD x,sin_add_two_pi]
theorem perR : Function.Periodic E.r (2*π) := by
  intro x; simp [r,E.perD x]
theorem perQ : Function.Periodic E.Q (2*π) := by
  intro x; simp [Q,E.perR x]

end Oval

end

section

open Real
namespace Oval
variable (E : Oval) (q : ℝ)

theorem speed : E.U q^2+E.V q^2 = E.D₁ q^2+(E.D q*E.r q)^2 := by
  have h := E.nz q
  unfold D₁ r
  field_simp
  linear_combination (E.U q^2+E.V q^2)* E.square q +
    (E.X q*E.V q - E.Y q*E.U q + E.d) * E.area q

theorem ddD : HasDerivAt E.D₁ ((E.r q^2-1)*E.D q) q := by
  apply ((((E.dx q).mul (E.du q)).add ((E.dy q).mul (E.dv q))).div
      (E.dD q) (E.nz q)).congr_deriv
  have n := E.nz q
  have a : E.X q*E.U q+E.Y q*E.V q = E.D₁ q*E.D q :=
    (div_mul_cancel₀ _ n).symm
  simp only [Pi.add_apply,Pi.mul_apply,a]
  field_simp
  nlinarith only [E.speed q,E.square q]

def C := E.X₀ q^2-E.Y₀ q^2
def S := 2*E.X₀ q*E.Y₀ q
theorem unit₂ : E.C q^2+E.S q^2=1 := by
  unfold C S
  linear_combination (E.X₀ q^2+E.Y₀ q^2+1)* E.unit q

theorem dC : HasDerivAt E.C (-2*E.r q*E.S q) q := by
  apply (((E.diffX q).pow 2).sub ((E.diffY q).pow 2)).congr_deriv
  unfold S; ring
theorem dS : HasDerivAt E.S (2*E.r q*E.C q) q := by
  apply (((E.diffX q).const_mul 2).mul (E.diffY q)).congr_deriv
  unfold C; ring

def A := E.D q*E.C q
def B := E.D q*E.S q
def A₁ := E.D₁ q*E.C q-2*E.D q*E.r q*E.S q
def B₁ := E.D₁ q*E.S q+2*E.D q*E.r q*E.C q

theorem dA : HasDerivAt E.A (E.A₁ q) q := by
  apply ((E.dD q).mul (E.dC q)).congr_deriv
  unfold A₁; ring
theorem dB : HasDerivAt E.B (E.B₁ q) q := by
  apply ((E.dD q).mul (E.dS q)).congr_deriv
  unfold B₁; ring

theorem dTwice : HasDerivAt (fun x => 2*E.D x*E.r x) (-2*E.D₁ q*E.r q) q := by
  apply (((E.dD q).const_mul 2).mul (E.dr q)).congr_deriv
  have n := E.nz q
  field_simp
  ring

theorem dA₁ : HasDerivAt E.A₁ (-E.Q q*E.A q) q := by
  apply (((E.ddD q).mul (E.dC q)).sub ((E.dTwice q).mul (E.dS q))).congr_deriv
  unfold Q A; ring
theorem dB₁ : HasDerivAt E.B₁ (-E.Q q*E.B q) q := by
  apply (((E.ddD q).mul (E.dS q)).add ((E.dTwice q).mul (E.dC q))).congr_deriv
  unfold Q B; ring

theorem wr : E.A q*E.B₁ q-E.B q*E.A₁ q=2*E.d := by
  have e : E.D q^2*E.r q=E.d := mul_div_cancel₀ _ (pow_ne_zero 2 (E.nz q))
  unfold A A₁ B B₁
  linear_combination 2*E.D q^2*E.r q*E.unit₂ q + 2*e

theorem contA : Continuous E.A := continuous_iff_continuousAt.mpr fun _ => (E.dA _).continuousAt
theorem contB : Continuous E.B := continuous_iff_continuousAt.mpr fun _ => (E.dB _).continuousAt
theorem contA₁ : Continuous E.A₁ := continuous_iff_continuousAt.mpr fun _ => (E.dA₁ _).continuousAt
theorem contB₁ : Continuous E.B₁ := continuous_iff_continuousAt.mpr fun _ => (E.dB₁ _).continuousAt
theorem perA : Function.Periodic E.A (2*π) := by
  intro x; simp [A,C,E.perD x,E.perX x,E.perY x]
theorem perB : Function.Periodic E.B (2*π) := by
  intro x; simp [B,S,E.perD x,E.perX x,E.perY x]
theorem perD₁ : Function.Periodic E.D₁ (2*π) := by
  intro x; simp [D₁,E.perD x,X,Y,U,V,sin_add_two_pi,cos_add_two_pi]
theorem perA₁ : Function.Periodic E.A₁ (2*π) := by
  intro x; simp [A₁,C,S,E.perD₁ x,E.perD x,E.perR x,E.perX x,E.perY x]
theorem perB₁ : Function.Periodic E.B₁ (2*π) := by
  intro x; simp [B₁,C,S,E.perD₁ x,E.perD x,E.perR x,E.perX x,E.perY x]

end Oval

end

section

open Real
namespace Oval
variable (E : Oval) (x y : ℝ)

/-- The Cauchy kernel of the Jacobi equation factors as the ordinary
sine times the scalar product of the two unoriented speed-one frames. -/
def dot := E.X₀ x * E.X₀ y + E.Y₀ x * E.Y₀ y
def G := (E.A x*E.B y-E.B x*E.A y)/(2*E.d)
def G₁ := (E.A x*E.B₁ y-E.B x*E.A₁ y)/(2*E.d)

theorem area₂ : E.D x*E.D y*(E.X₀ x*E.Y₀ y-E.Y₀ x*E.X₀ y) = E.d*sin (y-x) := by
  have hx := E.nz x
  have hy := E.nz y
  unfold X₀ Y₀ X Y d
  rw [sin_sub]
  field_simp

theorem formula : E.G x y = sin (y-x)*E.dot x y := by
  apply (div_eq_iff (mul_ne_zero two_ne_zero E.positive.ne')).2
  unfold A B C S dot
  linear_combination 2*(E.X₀ x*E.X₀ y+E.Y₀ x*E.Y₀ y)*E.area₂ x y

theorem dot_sq : E.dot x y ^ 2 + (E.X₀ x*E.Y₀ y-E.Y₀ x*E.X₀ y)^2 = 1 := by
  unfold dot
  linear_combination (E.X₀ y^2+E.Y₀ y^2)*E.unit x + E.unit y

theorem bound_dot : |E.dot x y| ≤ 1 := by
  apply abs_le.mpr
  have h := E.dot_sq x y
  constructor <;> nlinarith [sq_nonneg (E.X₀ x*E.Y₀ y-E.Y₀ x*E.X₀ y)]

theorem kernel_bound : |E.G x y| ≤ |sin (y-x)| := by
  rw [formula,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (E.bound_dot x y)

theorem dG : HasDerivAt (E.G x) (E.G₁ x y) y :=
  (((E.dB y).const_mul _).sub ((E.dA y).const_mul _)).div_const _
theorem dG₁ : HasDerivAt (E.G₁ x) (-E.Q y*E.G x y) y := by
  apply ((((E.dB₁ y).const_mul (E.A x)).sub
    ((E.dA₁ y).const_mul (E.B x))).div_const (2*E.d)).congr_deriv
  unfold G; ring
theorem contG : Continuous (E.G x) :=
  continuous_iff_continuousAt.mpr fun _ => (E.dG _ _).continuousAt
theorem contG₁ : Continuous (E.G₁ x) :=
  continuous_iff_continuousAt.mpr fun _ => (E.dG₁ _ _).continuousAt
theorem perG : Function.Periodic (E.G x) (2*π) := by
  intro s; simp [G,E.perA s,E.perB s]
theorem perG₁ : Function.Periodic (E.G₁ x) (2*π) := by
  intro s; simp [G₁,E.perA₁ s,E.perB₁ s]
theorem G_self : E.G x x=0 := by simp [formula]
theorem G₁_self : E.G₁ x x=1 := by
  unfold G₁
  rw [E.wr,div_self (mul_ne_zero two_ne_zero E.positive.ne')]

end Oval

end

end MigrationGeometry.Focus
