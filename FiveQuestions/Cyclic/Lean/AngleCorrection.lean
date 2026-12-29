import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local identities of the cyclic angular equation and tail proof. -/
namespace FiveQuestions.Cyclic

theorem transverse (u v a z : ℝ) :
    (-(v*a+u*z)*v)*(a*z) + (v*a+u*z)*u*(a*a-z*z)
      = (v*a+u*z)*(u*(a^2-z^2)-v*a*z) := by ring

theorem mean_zero (a z c : ℝ) (h : a^2 + z^2 = 1) :
    c*z/3 + c*((1/3:ℝ)*z*(a^2-z^2) - (2/3:ℝ)*a^2*z) = 0 := by
  linarith only [congrArg (fun y : ℝ => c*z*y) h]

theorem corrected_angles (α β γ δ c x y u v : ℝ) :
    (α - c*x) - (β - c*x) + (γ - c*y) - (δ - c*y) = u - v ↔
      α - β + γ - δ = u - v := by
  rw [show (α - c*x) - (β - c*x) + (γ - c*y) - (δ - c*y) =
    α - β + γ - δ by ring]

theorem angular_row (d e₀ e₁ e₂ e₃ b₀ b₁ θ π : ℝ) :
    (π+θ+e₀) - (θ+e₁) + (-d*b₀+e₂) - (-d*b₁+e₃) - π =
    d*(b₁-b₀) + e₀-e₁+e₂-e₃ := by ring

theorem angular_error {e₀ e₁ e₂ e₃ : ℝ}
    (h₀ : |e₀| ≤ 1/8000) (h₁ : |e₁| ≤ 1/8000)
    (h₂ : |e₂| ≤ 1/8000) (h₃ : |e₃| ≤ 1/8000) :
    |e₀-e₁+e₂-e₃| ≤ 1/2000 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem read_phases {p q a b l r m : ℝ}
    (hl : (p/2 - l) - (p/2 - a) = m*p)
    (hr : r - b = m*p)
    (h : q = r + (a-l)) :
    q - b = 2*m*p := by linarith

#print axioms transverse
#print axioms mean_zero
#print axioms corrected_angles
#print axioms angular_row
#print axioms angular_error
#print axioms read_phases
end FiveQuestions.Cyclic
