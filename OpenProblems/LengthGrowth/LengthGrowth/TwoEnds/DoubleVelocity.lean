import LengthGrowth.TwoEnds.DoubleArc
import LengthGrowth.ActualFlow.LoopPhysical

/-! # Check the full reflected velocity pointwise including both joins -/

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

theorem Solution.normal_eq (h : M.Solution) (ht : 0 < t) (z : ℝ) :
    elasticTerm (M.stride t) (M.K t) z = M.normal t z := by
  obtain ⟨u,σ,c⟩ := cell z
  simp only [elasticTerm,h.K_deriv M ht 2,Kjet]
  rw [c.fold,c.sq,one_mul,K,c.even,normal,c.even,
    bendForce,← mul_assoc,← mul_pow,inv_mul_cancel₀ (h.toRegular.stride_pos M t).ne',one_pow,one_mul]

def vx (j : ℤ) (t z : ℝ) :=
  M.normal t z * sin (M.lift j t z) + M.drift t z * cos (M.lift j t z) - M.loopX t z / 2

def vy (j : ℤ) (t z : ℝ) :=
  -M.normal t z * cos (M.lift j t z) + M.drift t z * sin (M.lift j t z) - M.loopY t z / 2

theorem Aligned.loop_velocity (h : M.Aligned j) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => M.loopX r z) (M.vx j t z) t ∧
    HasDerivAt (fun r => M.loopY r z) (M.vy j t z) t := by
  obtain ⟨u,σ,c⟩ := cell z
  obtain ⟨p,q⟩ := M.tangent_cell j t c
  obtain ⟨dx,dy⟩ := h.velocity M ht c.mem
  have a (r : ℝ) : M.loopX r z = σ*M.X r u := c.odd _
  have b (r : ℝ) : M.loopY r z = M.height r u := c.even _
  simp only [vx,vy,p,q,a,b,normal,drift,c.even,c.odd]
  constructor
  · apply (dx.const_mul σ).congr_deriv
    ring
  apply dy.congr_deriv
  rcases c.sign with rfl|rfl <;> ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.normal_eq
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.loop_velocity
