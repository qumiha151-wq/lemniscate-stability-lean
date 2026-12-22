import Migration.Carrier.MovingFrame.FrameEquations

/-! # All three free-end estimates in a smooth periodic frame -/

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


def Bounds (C : ℝ) : Prop :=
  (∀ f, OrderSum size 0 (R.zc f) ∧ OrderSum size 2 (R.yc f) ∧
    orderNorm size 0 (R.zc f) + orderNorm size 2 (R.yc f) ≤
      C * orderNorm size 0 (fun i => get i f)) ∧
  (∀ f, OrderSum size 0 (R.zm f) ∧ OrderSum size 2 (R.xm f) ∧ OrderSum size 0 (R.ym f) ∧
    orderNorm size 0 (R.zm f) + orderNorm size 2 (R.xm f) ≤
      C * orderNorm size 0 (fun i => get i f) ∧
    orderNorm size 0 (R.ym f) ≤ C * orderNorm size 0 (fun i => get i f))

theorem estimates : ∃ C : ℝ, 0 ≤ C ∧ R.Bounds C := by
  let X := price R.Ac R.sup
  let Y := price R.Am R.mass
  let C := max (max X Y) ‖R.trace‖
  have t : ‖R.trace‖ ≤ C := le_max_right ..
  have x : X ≤ C := (le_max_left X Y).trans (le_max_left ..)
  have y : Y ≤ C := (le_max_right X Y).trans (le_max_left ..)
  refine ⟨C,(norm_nonneg R.trace).trans t,fun f => ?_,fun f => ?_⟩
  · refine ⟨(read_plain _).1,(read_order 2 _).1,?_⟩
    unfold zc yc
    rw [(read_plain _).2,(read_order 2 _).2,(read_plain f).2]
    exact (price_bound ..).trans (mul_le_mul_of_nonneg_right x (norm_nonneg _))
  have e : R.xm f = fun i => raw 2 i (R.mass f) := funext (R.xm_eq f)
  rw [e]
  refine ⟨(read_plain _).1,(read_order 2 _).1,(read_plain _).1,?_,?_⟩
  · unfold zm
    rw [(read_plain _).2,(read_order 2 _).2,(read_plain f).2]
    exact (price_bound ..).trans (mul_le_mul_of_nonneg_right y (norm_nonneg _))
  unfold ym
  rw [(read_plain _).2,(read_plain f).2]
  exact (R.trace.le_opNorm f).trans (mul_le_mul_of_nonneg_right t (norm_nonneg _))

end Solver

theorem Frame.Diagonalizes.free_estimates {F : Frame a b d} (h : F.Diagonalizes P)
    (l : a < b) : ∃ (R : Solver P a b) (C : ℝ), 0 ≤ C ∧ R.Bounds C := by
  obtain ⟨R⟩ := h.free_inverse l
  exact ⟨R,R.estimates⟩

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Solver.estimates
#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.free_estimates
