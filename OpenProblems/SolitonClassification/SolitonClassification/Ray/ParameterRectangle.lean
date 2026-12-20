import SolitonClassification.Ray.TerminalDesign

/-! # One shooting rectangle for each sufficiently large number of oscillations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Rect (L a m q c δ H : ℝ) (n : ℕ) where
  d : Design L a m q c δ H
  top : ℝ
  width : H ≤ top
  low : H^6*upperMass < n*cycle
  high : n*cycle < top^6*lowerMass

theorem Design.rectangles {L a m q c δ H : ℝ} (d : Design L a m q c δ H) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Rect L a m q c δ H n) := by
  have w := tendsto_natCast_atTop_atTop.atTop_mul_const cycle_pos
  filter_upwards [w.eventually (eventually_gt_atTop (H^6*upperMass))] with n i
  have t := (tendsto_pow_atTop (by decide : 6 ≠ 0)).atTop_mul_const lower_pos
  obtain ⟨T,h,g⟩ := ((eventually_ge_atTop H).and
    (t.eventually (eventually_gt_atTop (n*cycle)))).exists
  exact ⟨⟨d,T,h,i,g⟩⟩

abbrev Controls := Cube.Space (Fin 4)

namespace Rect

variable {L a m q c δ H : ℝ} {n : ℕ} (r : Rect L a m q c δ H n)

def left (a H : ℝ) : Controls := ![-a,-(a/1000),H,leftTime]
def right : Controls := ![a,a/1000,r.top,rightTime]

theorem order : left a H ≤ r.right := by
  intro i
  fin_cases i
  · change -a ≤ a; linarith [r.d.bench.launch.pos]
  · change -(a/1000) ≤ a/1000; linarith [r.d.bench.launch.pos]
  · exact r.width
  · exact left_right.le

def domain := marked (fun y => y 0) (fun y => y 1) (fun y => y 2)
    (Icc (left a H) r.right) L q

theorem inside (t : Controls) (i : t ∈ Icc (left a H) r.right) :
    |t 0| ≤ a ∧ |t 1| ≤ a/1000 ∧ H ≤ t 2 ∧ t 3 ∈ Icc leftTime rightTime :=
  ⟨abs_le.mpr ⟨i.1 0,i.2 0⟩,abs_le.mpr ⟨i.1 1,i.2 1⟩,i.1 2,i.1 3,i.2 3⟩

end Rect

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Design.rectangles
#print axioms ClosedSimilarity.Limits.Ray.Rect.inside
