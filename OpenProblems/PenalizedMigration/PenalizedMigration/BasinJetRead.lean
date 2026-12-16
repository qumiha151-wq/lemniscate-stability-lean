import PenalizedMigration.BasinDifferential
import PenalizedMigration.BasinHomotopy

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

def read (g : ℝ → ℂ) := pair (pair (pair (deriv g)))

variable {γ y : ℝ → ℂ} {ε : ℝ} {x : ℝ}

theorem read_smooth (s : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (read y) :=
  pair_smooth (pair_smooth (pair_smooth (contDiff_infty_iff_deriv.mp s).2))

theorem recover (c : Loop y) (x : ℝ) :
    curvatureSecond y x = high (read y x) := by
  have v := (contDiff_infty_iff_deriv.mp c.smooth).2
  have t : tangent y = unit ∘ deriv y := rfl
  have b : curvature y = bend ∘ pair (deriv y) := by
    funext u
    rw [curvature,t,prolong_eq v (smooth_unit (c.regular u))]
    rfl
  have g : curvatureGradient y = grad ∘ pair (pair (deriv y)) := by
    funext u
    have s : ContDiffAt ℝ ∞ bend (pair (deriv y) u) := smooth_bend (c.regular u)
    rw [curvatureGradient,arcDerivative,b,prolong_eq (pair_smooth v) s]
    rfl
  have s : ContDiffAt ℝ ∞ grad (pair (pair (deriv y)) x) := smooth_grad (c.regular x)
  rw [curvatureSecond,arcDerivative,g,prolong_eq (pair_smooth (pair_smooth v)) s]
  rfl

private theorem pair_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (s : ContDiff ℝ ∞ g) : deriv (pair g) = pair (deriv g) := by
  funext u
  exact (((s.differentiable (by simp)) u).hasDerivAt.prodMk
    (((contDiff_infty_iff_deriv.mp s).2.differentiable (by simp)) u).hasDerivAt).deriv

theorem entries (s : ContDiff ℝ ∞ y) (u : ℝ) :
    read y u =
      (((iteratedDeriv 1 y u,iteratedDeriv 2 y u),(iteratedDeriv 2 y u,iteratedDeriv 3 y u)),
       ((iteratedDeriv 2 y u,iteratedDeriv 3 y u),(iteratedDeriv 3 y u,iteratedDeriv 4 y u))) := by
  have v := (contDiff_infty_iff_deriv.mp s).2
  have a := (contDiff_infty_iff_deriv.mp v).2
  have pair_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ℝ → E) : pair g u = (g u,deriv g u) := rfl
  simp only [read,pair_apply,pair_deriv (pair_smooth v),pair_deriv v,pair_deriv a,
    iteratedDeriv_succ,iteratedDeriv_zero]

theorem Within.read_near (p : Within γ ε y) (s : ContDiff ℝ ∞ γ) (u : ℝ) :
    dist (read y u) (read γ u) < ε := by
  rw [entries p.smooth,entries s]
  simp only [Prod.dist_eq,max_lt_iff]
  exact ⟨⟨⟨p.bound 1 (by decide) u,p.bound 2 (by decide) u⟩,
    ⟨p.bound 2 (by decide) u,p.bound 3 (by decide) u⟩⟩,
    ⟨⟨p.bound 2 (by decide) u,p.bound 3 (by decide) u⟩,
    ⟨p.bound 3 (by decide) u,p.bound 4 (by decide) u⟩⟩⟩

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.recover
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.entries
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.Within.read_near
