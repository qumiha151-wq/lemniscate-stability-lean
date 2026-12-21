import LengthGrowth.TwoEnds.ModeReadings

/-! # Decoupling the fourth order damping on the whole normalized interval -/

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

structure Modal : Prop extends M.Regular where
  equation : ∀ ξ, sin ξ = 0 → ∀ t, 0 < t → HasDerivAt (M.mode ξ) (M.rate ξ t) t

theorem Modal.law (h : M.Modal) (v : sin ξ = 0) (ht : 0 < t) :
    HasDerivAt (M.mode ξ)
      (-(M.width t)⁻¹^4 * ξ^4 * M.mode ξ t + M.force ξ t) t := by
  rw [← h.toRegular.parts M ξ t]
  exact h.equation ξ v t ht

end Data
end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.modal (e : D.Evolution x) : (D.data x).Modal := by
  refine ⟨e.regular D,fun ξ v t ht => ?_⟩
  rw [← e.rate_eq D ξ ht.le]
  apply (e.differentiate D v ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr using (e.mode_eq D ξ (le_of_lt hr)).symm

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.modal
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Modal.law
