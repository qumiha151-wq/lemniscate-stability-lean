import LengthGrowth.TwoEnds.DoubleVelocity

/-! # Pass from normalized time one to a physical free elastic evolution with explicit drift -/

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

def pathX (t z : ℝ) := loopScale t * M.loopX (loopClock t) z
def pathY (t z : ℝ) := loopScale t * M.loopY (loopClock t) z
def direction (j : ℤ) (t : ℝ) := M.lift j (loopClock t)
def physicalK (t z : ℝ) := (loopScale t)⁻¹ * M.K (loopClock t) z
def pace (t : ℝ) := loopScale t * M.stride (loopClock t)
def slide (t z : ℝ) := (loopScale t)⁻¹^3 * M.drift (loopClock t) z

theorem Solution.physical_force (h : M.Solution) (ht : 0 ≤ t) (z : ℝ) :
    elasticTerm (M.pace t) (M.physicalK t) z =
      (loopScale t)⁻¹^3 * M.normal (loopClock t) z := by
  rw [← h.normal_eq M (loopClock_pos ht)]
  unfold elasticTerm pace physicalK
  rw [iteratedDeriv_const_mul_field,mul_inv_rev]
  ring

theorem Aligned.physical_rate (h : M.Aligned j) (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (fun r => M.pathX r z)
      (elasticTerm (M.pace t) (M.physicalK t) z * sin (M.direction j t z) +
       M.slide t z * cos (M.direction j t z)) t ∧
    HasDerivAt (fun r => M.pathY r z)
      (-elasticTerm (M.pace t) (M.physicalK t) z * cos (M.direction j t z) +
       M.slide t z * sin (M.direction j t z)) t := by
  rw [h.toSolution.physical_force M ht]
  obtain ⟨p,q⟩ := h.loop_velocity M (loopClock_pos ht) z
  have k := loopScale_pos t
  constructor
  · apply ((loopScale_deriv ht).mul (p.comp t (loopClock_deriv ht))).congr_deriv
    simp only [Function.comp_apply,vx,slide,direction]
    field_simp
    ring
  apply ((loopScale_deriv ht).mul (q.comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,vy,slide,direction]
  field_simp
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.physical_rate
