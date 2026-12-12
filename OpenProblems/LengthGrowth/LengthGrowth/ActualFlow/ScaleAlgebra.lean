import LengthGrowth.ActualFlow.ScalePrimitive

/-! Exact Taylor formula for the quarter-arc curvature equation.
All nonlinear terms contain at most two spatial derivatives. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000


open Quarter

def localQuadratic (k p q u v z : ℝ) : ℝ :=
  -(5/2) * (u^2*q + u*(2*k+u)*z) - 3 * (2*p*u*v + (k+u)*v^2)
    - u^2/2 * (10*k^3 + 10*k^2*u + 5*k*u^2 + u^3)

def bNonlin (K u : ℝ → ℝ) (s : ℝ) : ℝ :=
  localQuadratic (K s) (deriv K s) (deriv (deriv K) s)
    (u s) (deriv u s) (deriv (deriv u) s) +
    variation K u s * deriv u s + gNonlin K u s * (deriv K s + deriv u s)

variable {K u : ℝ → ℝ}

theorem four_add (hK : ContDiff ℝ 4 K) (hu : ContDiff ℝ 4 u) :
    deriv (K+u) = deriv K + deriv u ∧
    deriv (deriv (K+u)) = deriv (deriv K) + deriv (deriv u) ∧
    deriv (deriv (deriv (deriv (K+u)))) =
      deriv (deriv (deriv (deriv K))) + deriv (deriv (deriv (deriv u))) := by
  have a {n : ℕ} {f g : ℝ → ℝ} (hn : 1 ≤ n)
      (hf : ContDiff ℝ (n : ℕ) f) (hg : ContDiff ℝ (n : ℕ) g) :
      deriv (f+g) = deriv f + deriv g := by
    have h : (n : WithTop ENat) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact funext fun x =>
      (((hf.differentiable h) x).hasDerivAt.add ((hg.differentiable h) x).hasDerivAt).deriv
  have h₁ : ContDiff ℝ 3 (deriv K) := hK.deriv'
  have h₂ : ContDiff ℝ 2 (deriv (deriv K)) := h₁.deriv'
  have h₃ : ContDiff ℝ 1 (deriv (deriv (deriv K))) := h₂.deriv'
  have g₁ : ContDiff ℝ 3 (deriv u) := hu.deriv'
  have g₂ : ContDiff ℝ 2 (deriv (deriv u)) := g₁.deriv'
  have g₃ : ContDiff ℝ 1 (deriv (deriv (deriv u))) := g₂.deriv'
  rw [a (n := 4) (by decide) hK hu, a (n := 3) (by decide) h₁ g₁,
    a (n := 2) (by decide) h₂ g₂, a (n := 1) (by decide) h₃ g₃]
  exact ⟨rfl,rfl,rfl⟩

theorem curvature_expand (hK : ContDiff ℝ 4 K) (hu : ContDiff ℝ 4 u)
    (h0 : u 0 = 0) (s : ℝ) :
    B (K+u) s = B K s + linearized K u s + bNonlin K u s := by
  obtain ⟨d1,d2,d4⟩ := four_add hK hu
  have hv := velocity_expand (hK.of_le (by norm_num)) (hu.of_le (by norm_num)) h0 s
  unfold B linearized bNonlin localQuadratic
  rw [hv,d4,d2,d1]
  simp only [Pi.add_apply]
  ring


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.curvature_expand
