import Migration.Carrier.PhaseLinear.SlowedPoint

/-! # A common macro inverse with constants independent of the physical interval length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

variable {P : MovingFrame.System} (G : Solver P A B)

structure Joint (K : ℝ) : Prop where
  sup : ∀ f, g.Equation P (supTimes a b) f (fun i => g.supY G i f) (fun i => g.supZ G i f) ∧
    Bounded (supScale a b) K f (fun i => g.supY G i f) (fun i => g.supZ G i f)
  mass : ∀ f, g.Equation P (massTimes a b) f (fun i => g.massY G i f) (fun i => g.massZ G i f) ∧
    Bounded (massScale a b) K f (fun i => g.massY G i f) (fun i => g.massZ G i f)
  point : ∀ f, OrderSum size 0 (fun i => (σ:ℂ)⁻¹ • g.massY G i f) ∧
    orderNorm size 0 (fun i => (σ:ℂ)⁻¹ • g.massY G i f) ≤ K * ‖f‖
  common : ∀ f i, g.massY G i (lift (incl a b) f) = g.supY G i f ∧
    g.massZ G i (lift (incl a b) f) = incl a b (g.supZ G i f)

theorem joint {K : ℝ} (u : G.Bounds K) : g.Joint G K where
  sup f := ⟨g.continuous_equation G f,g.continuous_bound G u f⟩
  mass f := ⟨g.integral_equation G f,g.integral_bound G u f⟩
  point := g.point_bound G u
  common := g.agrees G

theorem uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b σ}, ∀ g : Dilation A B a b σ, g.Joint G K := by
  obtain ⟨K,h,u⟩ := G.estimates
  exact ⟨K,h,fun g => g.joint G u⟩

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.joint
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.uniform
