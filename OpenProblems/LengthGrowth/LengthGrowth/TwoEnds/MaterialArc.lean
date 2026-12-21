import LengthGrowth.TwoEnds.MaterialLoop

/-! # Material arclength derivatives and equality of lengths for the same physical solution -/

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

def mx (Z : ℝ → ℝ → ℝ) := relabel M.pathX (pureZ Z)
def my (Z : ℝ → ℝ → ℝ) := relabel M.pathY (pureZ Z)
def mθ (j : ℤ) (Z : ℝ → ℝ → ℝ) := relabel (M.direction j) (pureZ Z)
def mkappa (Z : ℝ → ℝ → ℝ) := relabel M.physicalK (pureZ Z)
def mp (Z : ℝ → ℝ → ℝ) := relFirst M.pace M.physicalK (pureZ Z)
def ms (Z : ℝ → ℝ → ℝ) := relSecond M.pace M.physicalK (pureZ Z)
def mv (Z : ℝ → ℝ → ℝ) := relSpeed M.pace (pureZ Z)

structure Transported (j : ℤ) (Z : ℝ → ℝ → ℝ) : Prop extends M.Aligned j where
  trace : OdeTrace M.flowField Z
  labels : Labels (pureZ Z)

theorem Aligned.transport_exists (h : M.Aligned j) : ∃ Z, M.Transported j Z := by
  obtain ⟨Z,p,q⟩ := h.toSolution.labels M
  exact ⟨Z,h,p,q⟩

theorem Transported.material (h : M.Transported j Z) :
    Material j (M.mx Z) (M.my Z) (M.mθ j Z) (M.mkappa Z) (M.mp Z) (M.ms Z) (M.mv Z) :=
  (h.toAligned.physical M).to_material h.labels fun _ ht u =>
    ⟨h.toAligned.pureX M h.trace ht u,h.toAligned.pureY M h.trace ht u⟩

theorem Transported.same_length (h : M.Transported j Z) (ht : 0 ≤ t) :
    planeLength (M.mx Z t) (M.my Z t) = planeLength (M.pathX t) (M.pathY t) :=
  (material_length h.labels (h.material M) ht).trans ((h.toAligned.physical M).length ht).symm

theorem Transported.loop_length (h : M.Transported j Z) (ht : 0 ≤ t) :
    planeLength (M.mx Z t) (M.my Z t) = 2 * loopScale t * M.width (loopClock t) :=
  (h.same_length M ht).trans (h.toAligned.loop_length M ht)

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.material
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.same_length
