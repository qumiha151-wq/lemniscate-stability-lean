import LengthGrowth.TwoEnds.DoubleLabels
import LengthGrowth.ActualFlow.PureTime

/-! # Cancel tangential motion exactly along the transported labels -/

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

variable {Z : ℝ → ℝ → ℝ}

theorem Aligned.carriedX (h : M.Aligned j) (hz : OdeTrace M.flowField Z)
    (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => M.loopX s (Z (s-1) u))
      (M.normal t (Z (t-1) u) * sin (M.lift j t (Z (t-1) u))
        - M.loopX t (Z (t-1) u) / 2) t := by
  have hp := zero_lt_one.trans_le ht
  have hl := h.toRegular.stride_pos M t
  have c : LoopLocal (fun r z => M.stride r * cos (M.lift j r z)) :=
    fun _ _ ha hT => ((h.toRegular.stride M).comp continuous_fst).continuousOn.mul
      (Real.continuous_cos.comp_continuousOn (h.lift_local M ha hT))
  apply (loop_chain (F := M.loopX) (f := fun s => Z (s-1) u)
    c (fun _ hr z => (h.tangent M hr.le z).1) hp
    (h.loop_velocity M hp _).1 (M.label_velocity hz ht u)).congr_deriv
  unfold vx
  field_simp
  ring

theorem Aligned.pureX (h : M.Aligned j) (hz : OdeTrace M.flowField Z)
    (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun r => M.pathX r (pureZ Z r u))
      (elasticTerm (M.pace t) (M.physicalK t) (pureZ Z t u) *
        sin (M.direction j t (pureZ Z t u))) t := by
  rw [h.toSolution.physical_force M ht]
  apply ((loopScale_deriv ht).mul
    ((h.carriedX M hz (loopClock_ge ht) u).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,direction,pureZ]
  have hp := loopScale_pos t
  field_simp
  ring

theorem Aligned.carriedY (h : M.Aligned j) (hz : OdeTrace M.flowField Z)
    (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => M.loopY s (Z (s-1) u))
      (-M.normal t (Z (t-1) u) * cos (M.lift j t (Z (t-1) u))
        - M.loopY t (Z (t-1) u) / 2) t := by
  have hp := zero_lt_one.trans_le ht
  have hl := h.toRegular.stride_pos M t
  have c : LoopLocal (fun r z => M.stride r * sin (M.lift j r z)) :=
    fun _ _ ha hT => ((h.toRegular.stride M).comp continuous_fst).continuousOn.mul
      (Real.continuous_sin.comp_continuousOn (h.lift_local M ha hT))
  apply (loop_chain (F := M.loopY) (f := fun s => Z (s-1) u)
    c (fun _ hr z => (h.tangent M hr.le z).2) hp
    (h.loop_velocity M hp _).2 (M.label_velocity hz ht u)).congr_deriv
  unfold vy
  field_simp
  ring

theorem Aligned.pureY (h : M.Aligned j) (hz : OdeTrace M.flowField Z)
    (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun r => M.pathY r (pureZ Z r u))
      (-elasticTerm (M.pace t) (M.physicalK t) (pureZ Z t u) *
        cos (M.direction j t (pureZ Z t u))) t := by
  rw [h.toSolution.physical_force M ht]
  apply ((loopScale_deriv ht).mul
    ((h.carriedY M hz (loopClock_ge ht) u).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,direction,pureZ]
  have hp := loopScale_pos t
  field_simp
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.pureX
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.pureY
