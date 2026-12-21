import Migration.Carrier.ScaledDefect

/-! # Fast and slow coordinates remain separate in the explicit periodic correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y Z A B : ℝ → ℂ} {ε x : ℝ}

def row₀ (B : ℝ → ℂ) (x a : ℝ) := shape x * B a

def row₁ (e : ℝ) (B : ℝ → ℂ) (x a : ℝ) :=
  deriv shape x * B a + (e:ℂ) * shape x * deriv B a

def row₂ (e : ℝ) (B : ℝ → ℂ) (x a : ℝ) :=
  deriv (deriv shape) x * B a + 2*e*deriv shape x * deriv B a +
    (e:ℂ)^2 * shape x * deriv (deriv B) a

def row₃ (e : ℝ) (B : ℝ → ℂ) (x a : ℝ) :=
  deriv (deriv (deriv shape)) x * B a + 3*e*deriv (deriv shape) x * deriv B a +
    3*(e:ℂ)^2*deriv shape x * deriv (deriv B) a +
    (e:ℂ)^3 * shape x * deriv (deriv (deriv B)) a

theorem fast {f : ℝ → ℂ} (d : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (d.differentiable (by simp) x).hasDerivAt

theorem slow (d : ContDiff ℝ ∞ B) (ε x : ℝ) :
    HasDerivAt (fun y => B (ε*y)) ((ε:ℂ)*deriv B (ε*x)) x :=
  slow_d (fast d _)

theorem row₀_d (d : ContDiff ℝ ∞ B) (ε x : ℝ) :
    HasDerivAt (fun y => row₀ B y (ε*y)) (row₁ ε B x (ε*x)) x := by
  apply ((fast shape_smooth x).mul (slow d ε x)).congr_deriv
  unfold row₁
  ring

theorem row₁_d (d : ContDiff ℝ ∞ B) (ε x : ℝ) :
    HasDerivAt (fun y => row₁ ε B y (ε*y)) (row₂ ε B x (ε*x)) x := by
  apply (((fast (smooth_deriv shape_smooth) x).mul (slow d ε x)).add
    (((fast shape_smooth x).const_mul (ε:ℂ)).mul (slow (smooth_deriv d) ε x))).congr_deriv
  unfold row₂
  ring

theorem row₂_d (d : ContDiff ℝ ∞ B) (ε x : ℝ) :
    HasDerivAt (fun y => row₂ ε B y (ε*y)) (row₃ ε B x (ε*x)) x := by
  apply ((((fast (smooth_deriv (smooth_deriv shape_smooth)) x).mul (slow d ε x)).add
    (((fast (smooth_deriv shape_smooth) x).const_mul (2*(ε:ℂ))).mul
      (slow (smooth_deriv d) ε x))).add (((fast shape_smooth x).const_mul ((ε:ℂ)^2)).mul
      (slow (smooth_deriv (smooth_deriv d)) ε x))).congr_deriv
  unfold row₃
  ring

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.row₀_d
#print axioms MigrationGeometry.Carrier.Modulation.row₁_d
#print axioms MigrationGeometry.Carrier.Modulation.row₂_d
