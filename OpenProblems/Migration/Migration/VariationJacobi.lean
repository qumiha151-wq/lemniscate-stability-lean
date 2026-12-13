import Migration.VariationBundle
import Migration.AngularHeatGauge

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

namespace Evolution

theorem periodic (p : Evolution γ r f B A) (s t : ℝ) (ht : 0 < t) :
    Function.Periodic ((B s).position t) PhysicalModes.period := by
  rw [←p.periods s]
  exact (B s).periodic t ht

theorem jacobi (p : Evolution γ r f B A) (s : ℝ) {t : ℝ} (ht : 0<t) (u : ℝ) :
    let Y := (B s).position t
    let Z := launchNormal B s t
    HasDerivAt (fun v => launchNormal B s v u) (-normalForceVariation Y Z u +
      A s t u * arcDerivative Y Z u) t := by
  rw [←p.tangent s t ht]
  exact launchNormal_gauged_hasDerivAt B isOpen_univ p.smooth (fun a _ => p.elastic a)
    (mem_univ s) ht period_pos (fun a _ => p.periodic a t ht) u

/-- Differentiate in the launch parameter at fixed physical time first.
Now evaluate along the clock of one member, without differentiating
the clock in the launch parameter. -/
theorem native_jacobi (p : Evolution γ r f B A) (s : ℝ)
    {H : ℝ} {θ : ℝ → ℝ → ℝ} (pos : 0<r s)
    (h : 0 < H) (q : PhasePath H θ) (init : θ 0 = f s) {τ : ℝ} (hτ : τ ∈ Ioc 0 H) (u : ℝ) :
    let t := runTime (r s) θ τ
    let R := radiusFromPhase (r s) θ τ
    let z := launchNormal B s t
    let S := angularJet z
    let v := fun x => R*curvature ((B s).position t) x
    let w := deriv v u
    let j := deriv (deriv v) u
    let U := R^3*A s t u
    HasDerivAt (fun η => launchNormal B s (runTime (r s) θ η) u)
      (-S 4 u-(5/2)*(v u)^2*S 2 u+(U-5*v u*w)*S 1 u-
        (3*w^2+4*v u*j+(3/2)*(v u)^4)*z u) τ := by
  have ht : 0 < runTime (r s) θ τ := (runTime_zero _ _).symm.trans_lt (q.clock_strict pos hτ.1)
  have un : ∀ x, speed ((B s).position (runTime (r s) θ τ)) x = radiusFromPhase (r s) θ τ := by
    rw [(p.orbits s).realize h q init τ ⟨hτ.1.le,hτ.2⟩]
    exact uniform_native q pos _ τ
  have eq := angular_heat_hasDerivAt B isOpen_univ p.smooth (fun a _ => p.elastic a)
    (mem_univ s) (runTime (r s) θ) ht (q.clock_rate (r s) τ) un period_pos
      (fun a _ => p.periodic a _ ht) u
  dsimp only at eq
  rw [p.tangent s _ ht] at eq
  exact eq

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.jacobi
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.native_jacobi
