import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Algebraic checks for the derivatives in §6.1.
Here u = U²/2, V is U', γ is the mean of u and r' = u - γ.
A prime below means the displayed expression obtained by differentiating
with respect to the oscillator phase. -/
noncomputable section
namespace FiveQuestions.Words

theorem impulse_primitive (U V u a b : ℝ) (hv : V^2 = 1-u^2) :
    a^3 * (3*V^2*(-U*u)/9)
    + a^2*b * ((3/4-7*u^2/12)*(U*V))
    + a*b^2 * ((-1/2-V^2/6)*(-U*u))
    - b^3 * (3*u^2*U*V/36)
    = (V*a+u*b)*U*(-u*V*(a^2/3+b^2/12)+(u^2/2+3*V^2/4)*a*b) := by
  have h : (3/4-7*u^2/12)*(U*V) =
      U*(V*(u^2/2+3*V^2/4)-u*u*V/3) := by rw [hv]; ring
  have k : (-1/2-V^2/6)*(-U*u) =
      U*(u*(u^2/2+3*V^2/4)-u*V^2/12) := by rw [hv]; ring
  rw [h, k]
  ring

theorem h_derivative (U V u r γ : ℝ)
    (hu : U^2=2*u) (hv : V^2=1-u^2) :
    (V^2-U^2*u)*r + U*V*(u-γ) - u*(U*V) + γ*U*V =
    (1-3*u^2)*r := by
  rw [hu, hv]
  ring

def L1 (U V u r γ : ℝ) := U*(u/2+γ-γ*u^2/2)-V*r/2
def L2 (U V u r γ : ℝ) := U*V*(1+γ*u/2)+u*r

theorem longitudinal_left (U V u r γ : ℝ) (hv : V^2=1-u^2) :
    (u/2+γ-γ*u^2/2)*(U*V) - (1-3*u^2)*r/6 - r/3 = V*L1 U V u r γ := by
  unfold L1
  have h : V*(V*r/2) = (1-u^2)*r/2 := by rw [←hv]; ring
  rw [mul_sub, h]; ring

theorem longitudinal_right (U V u r γ : ℝ) :
    (u+γ*u^2/2)*(U*V) - (1-3*u^2)*r/3 + r/3 = u*L2 U V u r γ := by
  unfold L2
  ring

theorem longitudinal_cross (U V u r γ : ℝ) (hu : U^2=2*u) (hv : V^2=1-u^2) :
    (3*U^2*V*r+U^3*(u-γ))/12 + (-U*u*u+U*V^2)/3 +
    γ*(-U*u*u^2+2*u*U*V^2)/3 + γ*U*u + 2*U/3 =
    u*L1 U V u r γ + V*L2 U V u r γ := by
  unfold L1 L2
  have h : V*(U*V*(1+γ*u/2)) = U*(1-u^2)*(1+γ*u/2) := by rw [←hv]; ring
  have h3 : U^3 = U*(2*u) := by rw [←hu]; ring
  rw [mul_add V, h, h3, hu, hv]
  ring

theorem longitudinal_primitive (U V u r γ a b : ℝ)
    (hu : U^2=2*u) (hv : V^2=1-u^2) :
    a^2*((u/2+γ-γ*u^2/2)*(U*V) - (1-3*u^2)*r/6 - r/3) +
    a*b*((3*U^2*V*r+U^3*(u-γ))/12 + (-U*u*u+U*V^2)/3 +
      γ*(-U*u*u^2+2*u*U*V^2)/3 + γ*U*u + 2*U/3) +
    b^2*((u+γ*u^2/2)*(U*V) - (1-3*u^2)*r/3 + r/3) =
    (V*a+u*b)*(a*L1 U V u r γ + b*L2 U V u r γ) := by
  rw [longitudinal_left _ _ _ _ _ hv, longitudinal_cross _ _ _ _ _ hu hv,
    longitudinal_right]
  ring

end FiveQuestions.Words
#print axioms FiveQuestions.Words.impulse_primitive
#print axioms FiveQuestions.Words.h_derivative
#print axioms FiveQuestions.Words.longitudinal_primitive
