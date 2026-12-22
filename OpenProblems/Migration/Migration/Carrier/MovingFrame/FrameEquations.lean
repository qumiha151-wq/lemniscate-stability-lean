import Migration.Carrier.MovingFrame.CommonFrame

/-! # The Fourier equations and the common trajectory after change of frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {P : System}

namespace Solver
variable (R : Solver P a b)


def yc (f : ContinuousData a b) (i : Slot) := raw 2 i (R.sup f)
def zc (f : ContinuousData a b) (i : Slot) := get i (f + R.Ac (R.sup f))
def ym (f : IntegralData a b) (i : Slot) := get i (R.trace f)
def zm (f : IntegralData a b) (i : Slot) := get i (f + R.Am (R.mass f))
def xm (f : IntegralData a b) (i : Slot) := incl a b (R.ym f i)

theorem xm_eq (f : IntegralData a b) (i : Slot) : R.xm f i = raw 2 i (R.mass f) :=
  ((R.integral f).trace i).symm

theorem continuous_equation (f : ContinuousData a b) (i : Slot) :
    Evolves (R.yc f i) (incl a b (R.zc f i)) ∧
    HasSum (fun j => P.coeff a b i j * R.yc f j) (R.zc f i - get i f) := by
  refine ⟨R.continuous f i,?_⟩
  rw [zc,map_add,add_sub_cancel_left]
  exact R.continuous_op.rows _ _

theorem integral_equation (f : IntegralData a b) (i : Slot) :
    Evolves (R.ym f i) (R.zm f i) ∧
    HasSum (fun j => incl a b (P.coeff a b i j * R.ym f j)) (R.zm f i - get i f) := by
  refine ⟨(R.integral f).evolves i,?_⟩
  rw [zm,map_add,add_sub_cancel_left]
  exact R.integral_op.trace_rows (R.integral f).trace _

theorem common (f : ContinuousData a b) (i : Slot) :
    R.ym (R.inc f) i = R.yc f i ∧ R.zm (R.inc f) i = incl a b (R.zc f i) := by
  unfold ym yc zm zc
  rw [R.match_trace,R.match_mass,R.continuous_op.inc R.integral_op R.inclusion,
    ← map_add,R.inclusion.plain]
  exact ⟨rfl,rfl⟩

theorem classical (l : a ≤ b) (f : ContinuousData a b) :
    P.Classical l (R.sup f) f :=
  (R.continuous_op.classical_iff l _ _).mp (R.continuous f)

end Solver

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Solver.continuous_equation
#print axioms MigrationGeometry.Carrier.MovingFrame.Solver.integral_equation
#print axioms MigrationGeometry.Carrier.MovingFrame.Solver.common
#print axioms MigrationGeometry.Carrier.MovingFrame.Solver.classical
