import Migration.Carrier.PhaseLinear.DilationOrders

/-! # The normalized path and physical velocity are linear in the input -/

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

def supY (i : Slot) : ContinuousData a b →L[ℂ] Paths a b :=
  g.path.comp ((raw 2 i).comp (G.sup.comp (lift g.inv.path)))

def supZ (i : Slot) : ContinuousData a b →L[ℂ] Paths a b :=
  g.path.comp ((get i).comp
    ((ContinuousLinearMap.id ℂ _ + G.Ac.comp G.sup).comp (lift g.inv.path)))

def massY (i : Slot) : IntegralData a b →L[ℂ] Paths a b :=
  g.path.comp ((get i).comp (G.trace.comp (lift g.inv.mass)))

def massZ (i : Slot) : IntegralData a b →L[ℂ] Data a b :=
  g.mass.comp ((get i).comp
    ((ContinuousLinearMap.id ℂ _ + G.Am.comp G.mass).comp (lift g.inv.mass)))

theorem sup_y (f : ContinuousData a b) :
    (fun i => g.supY G i f) = g.path ∘ G.yc (lift g.inv.path f) := rfl

theorem sup_z (f : ContinuousData a b) :
    (fun i => g.supZ G i f) = g.path ∘ G.zc (lift g.inv.path f) := rfl

theorem mass_y (f : IntegralData a b) :
    (fun i => g.massY G i f) = g.path ∘ G.ym (lift g.inv.mass f) := rfl

theorem mass_z (f : IntegralData a b) :
    (fun i => g.massZ G i f) = g.mass ∘ G.zm (lift g.inv.mass f) := rfl

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.sup_y
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.sup_z
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_y
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_z
