import SolitonClassification.Counting.ReturnAngle

/-! # Limit of the unscaled determinant at an ordinary crossing. -/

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

variable {f g : ℕ → Track} {z : Frame} {u : ℝ} {x y : ℕ → ℝ}

theorem along_focus {P : ℕ → ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun t => P t.1 t.2) (focus u) (𝓝 A)) (v : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n => P n (x n)) atTop (𝓝 A) :=
  h.comp (tendsto_id.prodMk v)

def ordinaryAngle (u : ℝ) : ℝ := 2*M u^2*V u

theorem ordinary_pos (j : u∈Ioo (-crest) crest) (e : u≠0) : 0<ordinaryAngle u := by
  have m := (zero_rise (Ioo_subset_Icc_self j)).not.mpr e
  have v := rising j
  unfold ordinaryAngle
  positivity

theorem exact_det (p : Moving f z) (q : Moving g z) (i : Tendsto x atTop (𝓝 u))
    (j : Tendsto y atTop (𝓝 u)) :
    Tendsto (fun n => determinant (f n) (g n) (x n) (y n) (x n) (y n))
      atTop (𝓝 (Series.factor z^2*ordinaryAngle u)) := by
  obtain ⟨a,b⟩ := p.speed u
  obtain ⟨c,d⟩ := q.speed u
  have w := ((along_focus (P:=fun n => deriv (f n).X) a i).mul
    (along_focus (P:=fun n => deriv (g n).Y) d j)).add
    ((along_focus (P:=fun n => deriv (g n).X) c j).mul
    (along_focus (P:=fun n => deriv (f n).Y) b i))
  rw [show Series.factor z^2*ordinaryAngle u=
    Series.factor z*M u^2*(Series.factor z*V u)+
    Series.factor z*M u^2*(Series.factor z*V u) by rw [ordinaryAngle];ring]
  simpa only [determinant,rate_self] using w

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.exact_det
