import SolitonClassification.Limits.PhaseMatrix

/-! # The source of the second periodic correction, grouped by degree in the slow variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

structure Quad where
  base : Wave
  xx : Wave
  xy : Wave
  yy : Wave

namespace Quad
variable (q : Quad)

def val (x y : ℝ) := q.base+x^2 • q.xx+(x*y) • q.xy+y^2 • q.yy
def dx (x y : ℝ) := (2*x) • q.xx+y • q.xy
def dy (x y : ℝ) := x • q.xy+(2*y) • q.yy

def centered : Prop := avg q.base=0 ∧ avg q.xx=0 ∧ avg q.xy=0 ∧ avg q.yy=0

theorem means (a : q.centered) (x y : ℝ) :
    avg (q.val x y)=0 ∧ avg (q.dx x y)=0 ∧ avg (q.dy x y)=0 := by
  obtain ⟨i,j,k,l⟩ := a
  simp [val,dx,dy,i,j,k,l]

end Quad

def realSource : Quad :=
  ⟨oddPart 0 (-2) 0 2 0 0,
    oddPart (-1) 0 1 (2*γ) 1 (3*γ),
    evenPart (-2) (-γ) 3 (6*γ) 0 (-3),
    oddPart 0 0 (-2) 0 (-2) (-3*γ)⟩

def imagSource : Quad :=
  ⟨evenPart (2*γ) 2 0 0 2 0,
    evenPart 2 0 (-2) 0 0 2,
    oddPart (-1) 0 3 (-γ) 3 0,
    evenPart 0 (-γ) 1 0 0 (-1)⟩

theorem real_centered : realSource.centered := by
  simp only [Quad.centered,realSource,odd_mean,even_mean,and_self]

theorem imag_centered : imagSource.centered := by
  simp only [Quad.centered,imagSource,odd_mean,even_mean,and_self]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Quad.means
#print axioms ClosedSimilarity.Limits.Selected.real_centered
#print axioms ClosedSimilarity.Limits.Selected.imag_centered
