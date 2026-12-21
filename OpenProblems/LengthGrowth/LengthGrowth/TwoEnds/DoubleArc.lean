import LengthGrowth.TwoEnds.DoubleJet

/-! # The tangent on the full reflected loop has constant positive speed -/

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

variable {j : ℤ} {u σ : ℝ}

def loopX (t : ℝ) := twin 1 (M.X t)
def loopY (t : ℝ) := twin 0 (M.height t)
def drift (t : ℝ) := twin 1 (M.B t)
def normal (t : ℝ) := twin 0 (M.bendForce t)

theorem closed (t : ℝ) : Function.Periodic (M.loopX t) 4 ∧ Function.Periodic (M.loopY t) 4 :=
  ⟨twin_period _ _,twin_period _ _⟩

theorem Aligned.tangent (h : M.Aligned j) (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (M.loopX t) (M.stride t * cos (M.lift j t z)) z ∧
    HasDerivAt (M.loopY t) (M.stride t * sin (M.lift j t z)) z := by
  obtain ⟨u,σ,c⟩ := cell z
  obtain ⟨p,q,r,s⟩ := h.boundary M ht
  obtain ⟨b,k⟩ := M.tangent_cell j t c
  rw [b,k,stride]
  constructor
  · apply (twin_odd_d (fun y _ => (h.toRegular.spatial_X M t y).hasDerivWithinAt)
      ⟨p,q⟩ c).congr_deriv
    ring
  apply (twin_even_d (fun y _ => (h.toRegular.height_space M t y).hasDerivWithinAt)
    ⟨by rw [r,mul_zero],by rw [s,mul_zero]⟩ c).congr_deriv
  ring

theorem Aligned.smooth (h : M.Aligned j) (ht : 0 < t) :
    ContDiff ℝ ∞ (M.loopX t) ∧ ContDiff ℝ ∞ (M.loopY t) := by
  have e := h.lift_smooth M ht
  constructor
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun z => (h.tangent M ht.le z).1.differentiableAt,?_⟩
    rw [show deriv (M.loopX t) = fun z => M.stride t * cos (M.lift j t z) from
      funext fun z => (h.tangent M ht.le z).1.deriv]
    exact contDiff_const.mul e.cos
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (h.tangent M ht.le z).2.differentiableAt,?_⟩
  rw [show deriv (M.loopY t) = fun z => M.stride t * sin (M.lift j t z) from
    funext fun z => (h.tangent M ht.le z).2.deriv]
  exact contDiff_const.mul e.sin

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.tangent
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.smooth
