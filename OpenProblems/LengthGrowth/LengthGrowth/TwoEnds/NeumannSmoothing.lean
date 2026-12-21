import LengthGrowth.TwoEnds.NeumannRecovery

/-! # All spatial orders for the normalized curvature at positive times -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

theorem Solution.gain (h : M.Solution) (hs : 0 < s) (ha : s < a) (ht : a ≤ T)
    (v : Strip s T (n+1) false false M.V) :
    Strip a T (n+2) false false M.V := by
  obtain ⟨_,b⟩ := h.toModal.majorant M hs ha ht (n+1) (h.band M hs.le v)
  exact Synthesis.recover h.toRegular b

theorem Solution.positive_orders (h : M.Solution) (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T (n+1) false false M.V := by
  induction n generalizing a with
  | zero => exact h.start M ha.le T
  | succ n ih =>
    have j := half_lt_self ha
    exact h.gain M (half_pos ha) j ht (ih (half_pos ha) (j.le.trans ht))

theorem Solution.spatial_orders (h : M.Solution) (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n false false M.V ∧ Strip a T n true true M.P ∧ Strip a T n true true M.B := by
  have v := h.positive_orders M ha ht n
  exact ⟨v.down,h.stripP M ha.le v,h.stripB M ha.le v⟩

end Data
end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.orders (e : D.Evolution x) {s T : ℝ} (hs : 0 < s) (hT : s ≤ T) (r : ℕ) :
    Join.Strip s T r false false (D.V x) ∧ Join.Strip s T r true true (D.P x) ∧
    Join.Strip s T r true true (D.drift x) :=
  (e.fixed_interval D).spatial_orders _ hs hT r

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.orders
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.spatial_orders
