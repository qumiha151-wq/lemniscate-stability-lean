import LengthGrowth.TwoEnds.TwoReadings

/-! # Simultaneous solution of the two-arm load and the two scalar initial readings -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

structure System (K : ArmModel a) (l m η C D M N : ℝ) (n : ℤ) where
  right : Side a l D
  left : Side a m D
  pulse : Pulses l M N a.w η
  source : PulseSource right pulse
  R : MovingInverse l m a.w η C (ReferenceLaw K l m)
  T : Traces R.S C
  block : Coupling l (price D M N) (responseCost D C) (initialResponse right left T n)
    (toRight source.F)

namespace System
variable (U : System K l m η C D M N n)

def forced : JointInput →L[ℝ] Loads :=
  (ContinuousLinearMap.fst ℝ Loads Targets).comp U.block.U

def params : JointInput →L[ℝ] Targets :=
  (ContinuousLinearMap.snd ℝ Loads Targets).comp U.block.U

theorem right_load (g : Loads) (h : Targets) :
    (U.forced (g,h)).1 + U.source.F (U.params (g,h)) = g.1 :=
  congrArg Prod.fst (U.block.load g h)

theorem left_load (g : Loads) (h : Targets) : (U.forced (g,h)).2 = g.2 := by
  have e : (U.forced (g,h)).2 + 0 = g.2 := congrArg Prod.snd (U.block.load g h)
  rwa [add_zero] at e

theorem target (hl : 1 ≤ l) (d : 0 ≤ D) (g : Loads) (h : Targets) :
    measuredPair U.right U.pulse (m := m) n (U.T.U 0 (U.forced (g,h))) (U.params (g,h)) = h := by
  rw [exact_pair U.right U.left U.pulse hl d]
  exact U.block.data g h

theorem solve_size (hl : 1 ≤ l) (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N)
    (g : Loads) (h : Targets) :
    ‖U.forced (g,h)‖ + ‖U.params (g,h)‖ / sqrt l ≤
      (2+2*responseCost D C)*‖g‖ + (2+2*price D M N)*(‖h‖ / sqrt l) :=
  U.block.bound.uniform hl (price_nonneg d b c) g h

end System
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.System.left_load
#print axioms LengthGrowth.TwoEnds.Closing.System.right_load
#print axioms LengthGrowth.TwoEnds.Closing.System.target
#print axioms LengthGrowth.TwoEnds.Closing.System.solve_size
