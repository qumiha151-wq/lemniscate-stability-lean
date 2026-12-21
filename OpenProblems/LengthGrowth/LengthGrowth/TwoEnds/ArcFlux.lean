import LengthGrowth.TwoEnds.ArcDrawing

/-! # The velocity field differentiates to the time derivative of the scaled tangent -/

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

variable {z : ℝ}

theorem Solution.dX_space (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.dX t)
      (M.speed t * cos (M.angle t z) + M.width t * (-sin (M.angle t z) * M.spin t z))
      (Icc 0 1) z := by
  have j := h.toRegular.dangle M t z
  apply ((((h.dforce M ht hz).mul j.sin.hasDerivWithinAt).add
    ((h.dB M ht hz).mul j.cos.hasDerivWithinAt)).sub
    ((h.toRegular.spatial_X M t z).div_const 2).hasDerivWithinAt).congr_deriv
  simp only [spin]
  ring

theorem Solution.dY_space (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.dY t)
      (M.speed t * sin (M.angle t z) + M.width t * (cos (M.angle t z) * M.spin t z))
      (Icc 0 1) z := by
  have j := h.toRegular.dangle M t z
  apply ((((h.dforce M ht hz).neg.mul j.cos.hasDerivWithinAt).add
    ((h.dB M ht hz).mul j.sin.hasDerivWithinAt)).sub
    ((h.toRegular.spatial_Y M t z).div_const 2).hasDerivWithinAt).congr_deriv
  simp only [spin,Pi.neg_apply]
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.dX_space
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.dY_space
