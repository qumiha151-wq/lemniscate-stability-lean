import SolitonClassification.Sheets.SingleSheet

/-! # No spurious intersections on a single turn with bounded phase offsets -/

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

namespace Series

open LocalArc

theorem Located.one_sheet {s : Series} {a d β x y : ℕ → ℝ} {θ u v : ℝ} {z : Frame}
    (h : s.Located θ a d β z) (j : u∈Icc (-crest) crest)
    (l : Tendsto x atTop (𝓝 u)) (r : Tendsto y atTop (𝓝 v))
    (k : ∀ᶠ n in atTop, arcPoint (s.g n) (d n) (x n)=arcPoint (s.g n) (d n) (y n)) :
    x =ᶠ[atTop] y := by
  have w : Centered (s.lane θ a d β (s.anchor a d)) z 0 := by
    apply h.centered
    rw [gap_self,Complex.ofReal_zero]
    exact tendsto_const_nhds
  apply single_match w (h.moving _) h.live j l r
  filter_upwards [k] with n p
  have e := (zoom_eq (s.g n) (a:=a n) (b:=a n) rfl (d n) (d n) (β n) (s.anchor a d n)
    (x n) (y n)).mpr p
  simp only [lane,planeTrack,e,and_self]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.one_sheet
