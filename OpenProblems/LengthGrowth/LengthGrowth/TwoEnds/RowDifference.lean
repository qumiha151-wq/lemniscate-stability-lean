import LengthGrowth.TwoEnds.ExactRow

/-! # The exponentially small spatial operator comparing the truncated row with the cut reference -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {u : ℝ → ℝ}

def changeRow (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) :=
  exactPart a A d x - (core A x : ℂ) * armDefect a d x

theorem change_eq (h : Matching.Front a) (hA : 1 ≤ A) (d : LowJet) (hs : 0 ≤ s) :
    localChange a A d s + integralChange a A d s + contactChange a A d s =
      changeRow a A d s := by
  have i : accumulate (coeff a bulk) A d s = primitivePart (truncated a A) d s := rfl
  rw [changeRow,← full_eq h d hs,integralChange,i,bulk_sub h hA d hs]
  simp only [exactPart,row,localChange,contactChange,gap,clipped,coeff,full,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

theorem change_small (h : Matching.Front a) : Acts damp (changeRow a) := by
  apply (((local_small h).add (integral_small h)).add (contact_small h)).congr
  intro A hA d x px _
  exact change_eq h hA d px.le

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.change_eq
#print axioms LengthGrowth.TwoEnds.Cut.change_small
