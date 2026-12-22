import Migration.Carrier.PhaseLinear.SlowedTrace

/-! # A clock-independent normalized unknown and the physical forcing -/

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

variable {P : MovingFrame.System} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {S : Scale a b E} {K : ℝ}

structure Equation (P : MovingFrame.System) (T : Times S) (f : DataSum E)
    (y : Slot → Paths a b) (z : Slot → E) : Prop where
  motion : ∀ i, Evolves ((σ:ℂ)⁻¹ • y i) (S.into (z i))
  rows : ∀ i, HasSum (fun j => T.op (g.path (P.coeff A B i j)) (S.out (y j)))
    (z i - get i f)

def Bounded (S : Scale a b E) (K : ℝ) (f : DataSum E) (y : Slot → Paths a b) (z : Slot → E) :=
  OrderSum size 0 z ∧ OrderSum size 2 (S.out ∘ y) ∧
    orderNorm size 0 z + orderNorm size 2 (S.out ∘ y) ≤ K * ‖f‖

variable (G : Solver P A B)

theorem continuous_equation (f : ContinuousData a b) :
    g.Equation P (supTimes a b) f (fun i => g.supY G i f) (fun i => g.supZ G i f) := by
  rw [g.sup_y,g.sup_z]
  constructor
  · intro i
    have e := g.motion (G.continuous_equation (lift g.inv.path f) i).1
    rw [mass_incl] at e
    exact e
  intro i
  have e := g.path.hasSum (G.continuous_equation (lift g.inv.path f) i).2
  rw [map_sub,g.pull_zero] at e
  exact e

theorem integral_equation (f : IntegralData a b) :
    g.Equation P (massTimes a b) f (fun i => g.massY G i f) (fun i => g.massZ G i f) := by
  rw [g.mass_y,g.mass_z]
  constructor
  · intro i
    exact g.motion (G.integral_equation (lift g.inv.mass f) i).1
  intro i
  have e := g.mass.hasSum (G.integral_equation (lift g.inv.mass f) i).2
  rw [map_sub,g.mass_zero] at e
  apply e.congr_fun
  intro j
  rw [mass_incl,g.pull_mul]
  exact timeMul_incl _ _

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.continuous_equation
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.integral_equation
