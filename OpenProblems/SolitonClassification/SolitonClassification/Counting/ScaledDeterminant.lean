import SolitonClassification.Counting.PowerScale

/-! # Exact two-thirds power law for the crossing determinant. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

open LocalArc

variable {f g : ℕ → Track} {x y H : ℕ → ℝ} {B C : ℝ}

def angleConstant (B C : ℝ) := 2*twoThirds |cubicShift B C|

theorem angleConstant_pos (w : 0<B) (c : C≠0) : 0<angleConstant B C :=
  mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr (cubicShift_ne w c)) _)

theorem Meeting.det (h : Meeting f g x y) (a : FlatSpeed f H B) (b : FlatSpeed g H B)
    (i : Tendsto x atTop (𝓝 0)) (j : Tendsto y atTop (𝓝 0)) (k : ∀ n, 0<H n)
    (m : Tendsto (fun n => H n*((f n).X 0+(g n).X 0)) atTop (𝓝 C))
    (z : VerticalBalance f g H) (w : 0<B) (t : Tendsto H atTop atTop) :
    Tendsto (fun n => twoThirds (H n)*determinant (f n) (g n) (x n) (y n) (x n) (y n))
      atTop (𝓝 (B^2*angleConstant B C)) := by
  obtain ⟨u,v⟩ := h.cubes a b i j k m z w
  have d := ((a.drift k t i u).mul (b.vertical y j)).add ((b.drift k t j v).mul (a.vertical x i))
  rw [show B^2*angleConstant B C=B*twoThirds |cubicShift B C| *B+
    B*twoThirds |cubicShift B C| *B by rw [angleConstant];ring]
  apply d.congr
  intro n
  simp only [determinant,rate_self]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Meeting.det
