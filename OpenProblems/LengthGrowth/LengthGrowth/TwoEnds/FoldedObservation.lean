import LengthGrowth.TwoEnds.ActualError
import LengthGrowth.Inflections.TwoEndCount

/-! # The actual doubled curvature is exactly the reflected return used by the zero-count theorem -/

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


theorem twin_return (f : ℝ → ℝ) : folded (twin 0 f) = twin 0 f := by
  funext z
  obtain ⟨k,p⟩ := arcMirror_cell (z/2)
  let y := z-k • (4:ℝ)
  have h : y ∈ Ico (0:ℝ) 4 := by
    simp only [y,zsmul_eq_mul]
    constructor <;> linarith [p.1,p.2]
  rw [← (folded_period (twin 0 f)).sub_zsmul_eq (x := z) k,
    ← (twin_period 0 f).sub_zsmul_eq (x := z) k]
  change folded (twin 0 f) y = twin 0 f y
  rcases le_total y 2 with u|u
  · exact folded_left ⟨h.1,u⟩
  rw [folded_right ⟨u,h.2⟩,twin_first _ _ (show 4-y ∈ Icc (0:ℝ) 2 from
    ⟨by linarith [h.2],by linarith⟩),twin,arcFold_upper (by simp) (by simp)
      (show y/2 ∈ Icc (1:ℝ) 2 from ⟨by linarith,by linarith [h.2]⟩),
    pow_zero,one_mul,show (4-y)/2 = 2-y/2 by ring]

end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.across_eq (e : D.Evolution x) (t : ℝ) :
    D.observed x t ∘ across (D.span x t).2 (D.span x t).1 = (D.data x).K t := by
  funext z
  have p := (e.fixed_interval D).positive t
  rw [Function.comp_apply,observed,arcIndex,across,sub_add_cancel,
    show (D.span x t).2 + (D.span x t).1 = (D.data x).width t
      from (add_comm _ _).trans (D.width_eq x t).symm]
  congr 1
  field_simp

theorem Evolution.folded_eq (e : D.Evolution x) (t : ℝ) :
    folded (D.observed x t ∘ across (D.span x t).2 (D.span x t).1) = (D.data x).K t := by
  rw [e.across_eq D]
  exact Neumann.twin_return _

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.folded_eq
