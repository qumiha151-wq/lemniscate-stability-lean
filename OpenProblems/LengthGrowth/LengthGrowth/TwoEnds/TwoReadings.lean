import LengthGrowth.TwoEnds.TailControls

/-! # The joint scalar constraint for the pulse pair and the two-arm trace -/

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

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

def measuredPair (n : ℤ) (U : Paths) (z : Targets) :=
  observables l (weight l (truncated a l))
    (startFn l a.w p.offset W.first W.second U.1 z) -
    align n (value m (truncated a m) (U.2 0))

theorem exact_pair (hl : 1 ≤ l) (d : 0 ≤ D) (n : ℤ) (U : Paths) (z : Targets) :
    measuredPair p W (m := m) n U z = beta n p.diff q.diff (starts U) + z := by
  rw [measuredPair,measured_start p W hl d, beta_apply,p.diff.formula]
  change value l (truncated a l) (U.1 0) + z - align n (value m (truncated a m) (U.2 0)) =
    value l (truncated a l) (U.1 0) - align n (value m (truncated a m) (U.2 0)) + z
  abel

def toRight (F : Targets →L[ℝ] Forcing) : Targets →L[ℝ] Loads :=
  F.prod 0

theorem right_norm (F : Targets →L[ℝ] Forcing) : ‖toRight F‖ ≤ ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(F z,(0:Forcing))‖ ≤ _
  simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using F.le_opNorm z

theorem reference_coupling (T : Traces S C) (n : ℤ) (c : 0 ≤ C) (d : 0 ≤ D) (hl : 1 ≤ l)
    (e : m ≤ 4*l) (F : PulseSource p W) (b : 2*price D M N*responseCost D C ≤ l) :
    Nonempty (Coupling l (price D M N) (responseCost D C) (initialResponse p q T n)
      (toRight F.F)) :=
  couple p q T n c d hl e _ ((right_norm F.F).trans F.bound) b

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.exact_pair
#print axioms LengthGrowth.TwoEnds.Closing.reference_coupling
