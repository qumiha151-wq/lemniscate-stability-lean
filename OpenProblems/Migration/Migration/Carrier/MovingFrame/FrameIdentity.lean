import Migration.Carrier.MovingFrame.PrincipalFrame

/-! # Exact cancellation of the time derivative of the moving basis -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

namespace Frame
variable {F : Frame a b d} {P : System} {t : ℝ}

theorem Diagonalizes.first_order (h : F.Diagonalizes P) (s : t ∈ Icc a b) (x : ℝ) (v : Vec) :
    act F.R t x (act (F.law P).B t x v) = act (F.first P) t x v := by
  change act F.R t x (act (compose F.S (F.first P)) t x v) = _
  rw [act_compose,h.cancel t s]

theorem Diagonalizes.zero_order (h : F.Diagonalizes P) (s : t ∈ Icc a b) (x : ℝ) (v : Vec) :
    act F.R t x (act (F.law P).C t x v) = act (F.zeroth P) t x v := by
  change act F.R t x (act (compose F.S (F.zeroth P)) t x v) = _
  rw [act_compose,h.cancel t s]

theorem Diagonalizes.chain (h : F.Diagonalizes P) (s : t ∈ Icc a b)
    (x : ℝ) (f v w z : Vec) :
    act (dt F.R) t x v + act F.R t x
      (act F.S t x f + (System.diagonal (F.law P)).action t x v w z) =
    f + F.transformed P t x v w z := by
  simp only [System.action,System.diagonal,transformed,act_add,h.cancel t s,
    h.first_order s,h.zero_order s,← h.leading t s]
  simp only [first,zeroth,act_plus,act_minus,act_compose]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.chain
