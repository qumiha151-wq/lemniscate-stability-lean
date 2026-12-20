import SolitonClassification.Sheets.OpposingArcs

/-! # Actual opposite phases cross once near the inflection and cross transversely -/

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
variable {s : Series} {θ : ℝ} {a b d e : ℕ → ℝ} {z : Frame}

theorem focused_of_second {V : Frame} (h : Tendsto (fun n => s.H n^2 •
    (s.atFrame a d n-s.atFrame b e n)) atTop (𝓝 V)) : s.Focused b e (s.axis a d) := by
  have y := (s.high.inv_tendsto_atTop.mul h.snd_nhds).neg
  rw [zero_mul,neg_zero] at y
  apply y.congr
  intro n
  simp only [axis,Prod.smul_snd,Prod.snd_sub,smul_eq_mul,Pi.inv_apply,H]
  have p := (s.p n).Hp
  field_simp
  ring

theorem Pairing.exceptional (p : s.Pairing θ a d b e z (1/2))
    (v : s.Focused b e (s.axis a d)) (j : coefficient θ z≠0)
    (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e)) :
    s.Isolated θ a d b e 0 := by
  have l := crest_positive
  have i := p.left.live
  have u := factor_pos i
  have g := (left_centered p.left).pair (p.right.centered p.gap) i
    (show (0:ℝ)∈Ioo (-crest) crest from ⟨neg_lt_zero.mpr l,l⟩) ((label_half 0).mpr rfl)
  obtain ⟨I,h,x⟩ := p.left.controls (s.focus_same a d) (s.anchor a d)
  obtain ⟨J,k,y⟩ := p.right.controls v (s.anchor a d)
  apply g.flat (c:=factor z/12) (C:=2*factor z) (by positivity) (by positivity)
    (fun n => (s.p n).Hp) (inter_mem h k) _ j (p.opens q)
  filter_upwards [x,y] with n u w
  exact ⟨u.1.mono (inter_subset_left ..),w.2.mono (inter_subset_right ..)⟩

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.focused_of_second
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Pairing.exceptional
