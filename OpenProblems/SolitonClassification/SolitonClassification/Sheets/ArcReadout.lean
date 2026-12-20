import SolitonClassification.Sheets.OppositeIntersection

/-! # Read the complex center displacement directly from the local profile -/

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
def planar (z : Frame) (θ t : ℝ) : ℂ :=
  ↑(factor z*travel t)+↑(-atPhase vW θ*(factor z*M t))*Complex.I

theorem recover_plane {v : ℝ} (k : Sign v) (w : ℂ) :
    (w.re:ℂ)+↑(-v*(-v*w.im))*Complex.I=w := by
  rw [←mul_assoc,neg_mul_neg,←sq,sign_sq k,one_mul,Complex.re_add_im]

variable {s : Series} {θ t : ℝ} {a β d : ℕ → ℝ} {z : Frame}

theorem Located.planar_limit (h : s.Located θ a d β z) (t : ℝ) :
    Tendsto (fun x => zoom (s.g x.1) (a x.1) (d x.1) (β x.1)
      (s.anchor a d x.1) x.2) (focus t) (𝓝 (planar z θ t)) := by
  have y : Centered (s.lane θ a d β (s.anchor a d)) z 0 := by
    apply h.centered
    rw [gap_self,Complex.ofReal_zero]
    exact tendsto_const_nhds
  have b := y.x t trivial
  simp only [add_zero] at b
  have k := b.ofReal.add (((y.y t trivial).const_mul (-atPhase vW θ)).ofReal.mul_const Complex.I)
  exact k.congr fun _ => recover_plane h.zero.unit _

theorem planar_half (z : Frame) (θ : ℝ) :
    planar z θ span=↑(factor z*(span*γ)) := by
  have u := travel_half 0
  have v := (half_motion 0).1
  simp only [zero_add,travel_zero] at u
  simp only [zero_add,origin_data.1,neg_zero] at v
  simp [planar,u,show M span=0 from v]

theorem Located.half_gap (h : s.Located θ a d β z) :
    Tendsto (s.initialGap a (s.phaseShift d span) β (s.anchor a d))
      atTop (𝓝 (↑(factor z*(span*γ)):ℂ)) := by
  rw [←planar_half z θ]
  apply ((h.planar_limit span).comp (at_focus span)).congr
  intro n
  simp only [Function.comp_apply,zoom,drawn,initialGap,H,anchor,atFrame,phaseShift]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.planar_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.half_gap
