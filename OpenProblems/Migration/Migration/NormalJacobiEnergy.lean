import Migration.CurveKinematics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The periodic quadratic estimate for the normal linearization of the
free elastic force. The two-time perturbation theorem uses separate dynamics. -/

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi

def pairing (k k₁ k₂ z z₁ z₂ z₄ : ℝ) : ℝ :=
  -z*(z₄+(5/2)*k^2*z₂+5*k*k₁*z₁+(3*k₁^2+4*k*k₂+(3/2)*k^4)*z)
    +(1/2)*k*(k₂+k^3/2)*z^2

def potential (a k k₁ k₂ : ℝ) : ℝ :=
  (2*a-3)*k₁^2 + (2*a-7/2)*k*(k₂+k^3/2) + (a^2-a+1/2)*k^4

def squareForm (a k k₁ k₂ z z₁ z₂ : ℝ) : ℝ :=
  -(z₂+a*k^2*z)^2-(2*a-5/2)*(k^2*z₁^2)+potential a k k₁ k₂*z^2

theorem integrated_square (a : ℝ) (k k₁ k₂ z z₁ z₂ z₃ z₄ : ℝ → ℝ) (L : ℝ)
    (hk : ∀x,HasDerivAt k (k₁ x) x) (hk₁ : ∀x,HasDerivAt k₁ (k₂ x) x)
    (hz : ∀x,HasDerivAt z (z₁ x) x) (hz₁ : ∀x,HasDerivAt z₁ (z₂ x) x)
    (hz₂ : ∀x,HasDerivAt z₂ (z₃ x) x) (hz₃ : ∀x,HasDerivAt z₃ (z₄ x) x)
    (ck₂ : Continuous k₂) (cz₄ : Continuous z₄)
    (pk : k L=k 0) (pk₁ : k₁ L=k₁ 0) (pz : z L=z 0)
    (pz₁ : z₁ L=z₁ 0) (pz₂ : z₂ L=z₂ 0) (pz₃ : z₃ L=z₃ 0) :
    (∫x in (0:ℝ)..L,pairing (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x) (z₄ x)) =
    ∫x in (0:ℝ)..L,squareForm a (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x) := by
  let flux := fun x => z₁ x*z₂ x-z x*z₃ x+
    (2*a-5/2)*(k x^2*z x*z₁ x)-(2*a)*(k x*k₁ x*z x^2)
  let A := fun x => pairing (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x) (z₄ x)
  let B := fun x => squareForm a (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x)
  have d (x) : HasDerivAt flux (A x-B x) x := by
    have h := (((((hz₁ x).mul (hz₂ x)).sub ((hz x).mul (hz₃ x))).add
      (((((hk x).pow 2).mul (hz x)).mul (hz₁ x)).const_mul (2*a-5/2))).sub
      ((((hk x).mul (hk₁ x)).mul ((hz x).pow 2)).const_mul (2*a)))
    apply h.congr_deriv
    dsimp [A,B,pairing,squareForm,potential]
    ring
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have ck₁ : Continuous k₁ := continuous_iff_continuousAt.mpr fun x => (hk₁ x).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun x => (hz x).continuousAt
  have cz₁ : Continuous z₁ := continuous_iff_continuousAt.mpr fun x => (hz₁ x).continuousAt
  have cz₂ : Continuous z₂ := continuous_iff_continuousAt.mpr fun x => (hz₂ x).continuousAt
  have ca : Continuous A := by dsimp [A,pairing]; fun_prop
  have cb : Continuous B := by dsimp [B,squareForm,potential]; fun_prop
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L) (fun x _ => d x)
    ((ca.sub cb).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable ..) (cb.intervalIntegrable ..)] at ft
  have ends : flux L=flux 0 := by simp [flux,pk,pk₁,pz,pz₁,pz₂,pz₃]
  rw [ends,sub_self] at ft
  exact sub_eq_zero.mp ft

theorem squareForm_le (a k k₁ k₂ z z₁ z₂ : ℝ) (ha : 5/4 ≤ a) :
    squareForm a k k₁ k₂ z z₁ z₂ ≤ potential a k k₁ k₂*z^2 := by
  dsimp [squareForm]
  linarith only [sq_nonneg (z₂+a*k^2*z), mul_nonneg (show 0 ≤ 2*a-5/2 by linarith)
    (mul_nonneg (sq_nonneg k) (sq_nonneg z₁))]

theorem potential_seven_fourths (k k₁ k₂ : ℝ) :
    potential (7/4) k k₁ k₂ = (29/16)*k^4+k₁^2/2 := by unfold potential; ring

#print axioms integrated_square
#print axioms squareForm_le
#print axioms potential_seven_fourths
end MigrationGeometry.NormalJacobi

