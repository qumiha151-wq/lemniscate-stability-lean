import Migration.Carrier.PhaseLinear.SlowedPaths

/-! # The continuous and integral solutions agree in physical time -/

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

theorem mass_included (f : IntegralData a b) :
    (fun i => incl a b (g.massY G i f)) = g.mass ∘ G.xm (lift g.inv.mass f) := by
  funext i
  change incl a b (g.path (G.ym _ i)) = g.mass (incl A B (G.ym _ i))
  rw [g.mass_incl]
  rfl

theorem agrees (f : ContinuousData a b) (i : Slot) :
    g.massY G i (lift (incl a b) f) = g.supY G i f ∧
      g.massZ G i (lift (incl a b) f) = incl a b (g.supZ G i f) := by
  have e := G.common (lift g.inv.path f) i
  change g.path (G.ym (lift g.inv.mass _) i) = g.path (G.yc (lift g.inv.path f) i) ∧
    g.mass (G.zm (lift g.inv.mass _) i) = incl a b (g.path (G.zc (lift g.inv.path f) i))
  rw [g.commutes G.inclusion,e.1,e.2,g.mass_incl]
  trivial

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_included
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.agrees
